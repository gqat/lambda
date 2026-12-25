(*
  Böhm's theorem.

    M, N closed β-normal forms, not βη-equal
      ⟹  there are P₁ .. Pᵣ with  M P₁ .. Pᵣ = λx y. x
                              and  N P₁ .. Pᵣ = λx y. y

  The proof is a program, separate computes the Ps. See bohm.md.
  Run with: ocaml bohm.ml
*)

type term =
  (* n *)
  | T_var of int
  (* λ. M *)
  | T_lambda of term
  (* M N *)
  | T_apply of term * term

(* a β-normal form, λ. .. λ. head args, the head is an index *)
type tree = { lambdas : int; head : int; args : tree list }

let tree term =
  let rec under lambdas term =
    match term with
    | T_lambda body -> under (lambdas + 1) body
    | T_var _ | T_apply _ -> spine lambdas [] term
  and spine lambdas args term =
    match term with
    | T_var head -> { lambdas; head; args }
    | T_apply (funct, arg) -> spine lambdas (under 0 arg :: args) funct
    | T_lambda _ -> invalid_arg "not a β-normal form"
  in
  under 0 term

(* adds by to the indices that point out of the first cutoff binders *)
let rec shift ~by ~cutoff { lambdas; head; args } =
  let inner = cutoff + lambdas in
  let head = if head >= inner then head + by else head in
  { lambdas; head; args = List.map (shift ~by ~cutoff:inner) args }

let rec occurs var { lambdas; head; args } =
  let var = var + lambdas in
  Int.equal head var || List.exists (occurs var) args

let variable head = { lambdas = 0; head; args = [] }

(* λ. M 0 ⟶ M, when 0 is not in M *)
let rec eta { lambdas; head; args } =
  let rec drop lambdas head reversed =
    match reversed with
    | { lambdas = 0; head = 0; args = [] } :: rest
      when lambdas > 0 && head <> 0 && not (List.exists (occurs 0) rest) ->
        drop (lambdas - 1) (head - 1)
          (List.map (shift ~by:(-1) ~cutoff:0) rest)
    | _ -> { lambdas; head; args = List.rev reversed }
  in
  drop lambdas head (List.rev_map eta args)

(* the same term with more λs in front *)
let expand lambdas node =
  let by = lambdas - node.lambdas in
  let added = List.init by (fun index -> variable (by - 1 - index)) in
  {
    lambdas;
    head = node.head + by;
    args = List.map (shift ~by ~cutoff:0) node.args @ added;
  }

(* the arguments, all of them closed *)
type argument =
  (* λa₁ .. aₙ f. f a₁ .. aₙ *)
  | A_tupler of int
  (* λa₁ .. aₙ. aᵢ, counting i from 0 *)
  | A_select of int * int
  (* λa₁ .. aₙ. λx y. x, or λx y. y *)
  | A_answer of int * bool
  (* λx. x, it is going to be thrown away *)
  | A_unused

let rec first_difference index lefts rights =
  match (lefts, rights) with
  | left :: _, right :: _ when eta left <> eta right -> (index, left, right)
  | _ :: lefts, _ :: rights -> first_difference (index + 1) lefts rights
  | _ -> invalid_arg "no difference"

(* left and right are β-normal forms under depth variables, not βη-equal.
   The variable of level l becomes a tupler of base * (l + 1),
   and no node has base arguments or more. *)
let rec descend ~base ~depth left right =
  let lambdas = max left.lambdas right.lambdas in
  let left = expand lambdas left and right = expand lambdas right in
  let inside = depth + lambdas in
  let tuplers =
    List.init lambdas (fun index -> A_tupler (base * (depth + index + 1)))
  in
  let size node = base * (inside - node.head) in
  (* how many arguments the head still waits for *)
  let wants node = size node - List.length node.args + 1 in
  let wants_left = wants left and wants_right = wants right in
  if wants_left <> wants_right then
    (* different heads, or the same one with different numbers of
       arguments: each side calls a different one of the next arguments *)
    let last = max wants_left wants_right in
    let answer node value =
      A_answer (List.length node.args + last - 1, value)
    in
    let argument index =
      if Int.equal (index + 1) wants_left then answer left true
      else if Int.equal (index + 1) wants_right then answer right false
      else A_unused
    in
    tuplers @ List.init last argument
  else
    (* same head, same number of arguments: go into one that differs *)
    let index, left_arg, right_arg = first_difference 0 left.args right.args in
    tuplers
    @ List.init (wants_left - 1) (fun _ -> A_unused)
    @ (A_select (index, size left) :: descend ~base ~depth:inside left_arg right_arg)

let rec widest measure node =
  List.fold_left
    (fun most arg -> max most (widest measure arg))
    (measure node) node.args

(* None when the two are βη-equal *)
let separate left right =
  let left = tree left and right = tree right in
  if eta left = eta right then None
  else
    let most measure = max (widest measure left) (widest measure right) in
    let args = most (fun node -> List.length node.args) in
    let lambdas = most (fun node -> node.lambdas) in
    Some (descend ~base:(1 + args + lambdas) ~depth:0 left right)

(* checking, by running them *)

type value =
  | V_lambda of (value Lazy.t -> value)
  (* a variable, by level, applied to arguments, the last one first *)
  | V_neutral of int * value Lazy.t list

let rec eval env term =
  match term with
  | T_var var -> Lazy.force (List.nth env var)
  | T_lambda body -> V_lambda (fun arg -> eval (arg :: env) body)
  | T_apply (funct, arg) -> apply (eval env funct) (lazy (eval env arg))

and apply funct arg =
  match funct with
  | V_lambda body -> body arg
  | V_neutral (level, args) -> V_neutral (level, arg :: args)

let fresh level = Lazy.from_val (V_neutral (level, []))

let rec quote depth value =
  match value with
  | V_lambda body -> T_lambda (quote (depth + 1) (body (fresh depth)))
  | V_neutral (level, args) ->
      List.fold_right
        (fun arg funct -> T_apply (funct, quote depth (Lazy.force arg)))
        args
        (T_var (depth - 1 - level))

let rec lambdas count body =
  if count = 0 then body else T_lambda (lambdas (count - 1) body)

let yes = lambdas 2 (T_var 1)
let no = lambdas 2 (T_var 0)

let term_of argument =
  match argument with
  | A_tupler size ->
      let rec call index funct =
        if index = 0 then funct
        else call (index - 1) (T_apply (funct, T_var index))
      in
      lambdas (size + 1) (call size (T_var 0))
  | A_select (index, size) -> lambdas size (T_var (size - 1 - index))
  | A_answer (size, value) -> lambdas size (if value then yes else no)
  | A_unused -> T_lambda (T_var 0)

(* the normal form of M P₁ .. Pᵣ *)
let run term args =
  let value =
    List.fold_left
      (fun value arg -> apply value (lazy (eval [] (term_of arg))))
      (eval [] term) args
  in
  quote 0 value

let separated left right =
  match separate left right with
  | None -> false
  | Some args -> run left args = yes && run right args = no

(* examples *)

let v var = T_var var
let lam body = T_lambda body
let ( $ ) funct arg = T_apply (funct, arg)

let show_argument argument =
  match argument with
  | A_tupler size -> Printf.sprintf "T%d" size
  | A_select (index, size) -> Printf.sprintf "π%d/%d" index size
  | A_answer (size, true) -> Printf.sprintf "K%d·true" size
  | A_answer (size, false) -> Printf.sprintf "K%d·false" size
  | A_unused -> "I"

(* runs of the same argument are written once, with the length *)
let show_arguments args =
  let add argument runs =
    match runs with
    | (other, count) :: rest when other = argument ->
        (other, count + 1) :: rest
    | _ -> (argument, 1) :: runs
  in
  let show (argument, count) =
    if count = 1 then show_argument argument
    else Printf.sprintf "%s×%d" (show_argument argument) count
  in
  String.concat " " (List.map show (List.fold_right add args []))

let failed = ref false

let check name passed =
  if not passed then failed := true;
  Printf.printf "%s  %s\n%!" (if passed then "ok  " else "FAIL") name

let pair name left right =
  check name (separated left right);
  Option.iter
    (fun args -> Printf.printf "        %s\n" (show_arguments args))
    (separate left right)

(* every β-normal form of this size under depth variables,
   the size counts the λs and the variables *)
let rec forms ~depth size =
  List.concat_map
    (fun count ->
      let depth = depth + count in
      List.concat_map
        (fun args ->
          List.init depth (fun head -> { lambdas = count; head; args }))
        (spines ~depth (size - count - 1)))
    (List.init size Fun.id)

(* every list of normal forms with sizes that add up to size *)
and spines ~depth size =
  if size = 0 then [ [] ]
  else
    List.concat_map
      (fun first ->
        List.concat_map
          (fun arg ->
            List.map (fun rest -> arg :: rest) (spines ~depth (size - first)))
          (forms ~depth first))
      (List.init size (fun index -> index + 1))

let rec term { lambdas = count; head; args } =
  lambdas count
    (List.fold_left (fun funct arg -> funct $ term arg) (v head) args)

let () =
  let i = lam (v 0) in
  let one = lam (lam (v 1 $ v 0)) in
  let two = lam (lam (v 1 $ (v 1 $ v 0))) in
  let three = lam (lam (v 1 $ (v 1 $ (v 1 $ v 0)))) in
  pair "true and false" yes no;
  pair "2 and 3" two three;
  pair "I and ω" i (lam (v 0 $ v 0));
  check "I and 1 are η-equal" (Option.is_none (separate i one))

let () =
  (* x is the head at two depths, with 3 arguments and with 2 or 6 *)
  let x = v 0 in
  let six = x $ x $ x $ x $ x $ x $ x in
  pair "x (x x) x and x (x x x x x x) x"
    (lam (x $ (x $ x) $ x))
    (lam (x $ six $ x));
  (* two variables, each at two depths *)
  let x = v 2 and y = v 1 in
  let deep last = lam (lam (lam (x $ (y $ (x $ (y $ last)))))) in
  pair "x (y (x (y x))) and x (y (x (y y)))" (deep x) (deep y);
  (* one side has to be η-expanded *)
  pair "λx y. x y y and λx. x"
    (lam (lam (v 1 $ v 0 $ v 0)))
    (lam (v 0));
  (* λs that η would remove, they take arguments too *)
  let long count = term (expand (count + 1) (tree (lam (v 0)))) in
  pair "λx y₁..y₇. x y₁..y₇ and λx. x x" (long 7) (lam (v 0 $ v 0));
  pair "λx y₁..y₈. x y₁..y₈ and λx y. x" (long 8) yes

let () =
  let all =
    List.concat_map (forms ~depth:0) [ 1; 2; 3; 4; 5; 6 ]
  in
  let normal = List.filter (fun node -> eta node = node) all in
  let terms = List.map term normal in
  let pairs = ref 0 and wrong = ref 0 in
  List.iteri
    (fun i left ->
      List.iteri
        (fun j right ->
          if i <> j then (
            incr pairs;
            if not (separated left right) then incr wrong))
        terms)
    terms;
  check
    (Printf.sprintf "%d βη-normal forms up to size 6, %d ordered pairs"
       (List.length terms) !pairs)
    (!pairs > 0 && !wrong = 0);
  let few =
    List.filter
      (fun node -> eta node = node)
      (List.concat_map (forms ~depth:0) [ 1; 2; 3; 4 ])
  in
  let long node = term (expand (node.lambdas + 9) node) in
  check "the forms up to size 4, one side with 9 more λs"
    (List.for_all
       (fun left ->
         List.for_all
           (fun right ->
             left = right
             || separated (long left) (term right)
                && separated (term left) (long right))
           few)
       few);
  (* with their η-expansions, which must come back as equal *)
  check "a form and its η-reduct are not separated"
    (List.for_all
       (fun node -> Option.is_none (separate (term node) (term (eta node))))
       all);
  if !failed then exit 1

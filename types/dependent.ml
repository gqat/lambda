(*
  Types that can talk about programs.

    refl Nat 4  :  Eq Nat (add 2 2) 4

  Checking this line runs add 2 2, so the type checker needs an evaluator,
  and two types are the same when they have the same normal form.

  Here Type : Type, which makes this inconsistent as a logic, see dependent.md.
  Run with: ocaml dependent.ml
*)

type index = int
type level = int
type name = string

type term =
  (* Type *)
  | T_type
  (* n *)
  | T_var of index
  (* (x : A) → B *)
  | T_forall of name * term * term
  (* λx. M *)
  | T_lambda of name * term
  (* M N *)
  | T_apply of term * term
  (* x : A = M; N *)
  | T_let of name * term * term * term
  (* (M : A) *)
  | T_annot of term * term

type value =
  | V_type
  | V_forall of name * value * closure
  | V_lambda of name * closure
  | V_neutral of neutral

and neutral =
  (* x *)
  | N_var of level
  (* n V *)
  | N_apply of neutral * value

and closure = { env : value list; body : term }

exception Type_error of string

let error message = raise (Type_error message)

(* evaluation, the same as in nbe.ml *)

let rec eval env term =
  match term with
  | T_type -> V_type
  | T_var var -> List.nth env var
  | T_forall (name, param, body) ->
      V_forall (name, eval env param, { env; body })
  | T_lambda (name, body) -> V_lambda (name, { env; body })
  | T_apply (funct, arg) -> apply (eval env funct) (eval env arg)
  | T_let (_name, _annot, arg, body) -> eval (eval env arg :: env) body
  | T_annot (term, _annot) -> eval env term

and apply funct arg =
  match funct with
  | V_lambda (_name, closure) -> enter closure arg
  | V_neutral funct -> V_neutral (N_apply (funct, arg))
  | V_type | V_forall _ -> assert false

and enter closure arg = eval (arg :: closure.env) closure.body

let var level = V_neutral (N_var level)

let rec quote size value =
  match value with
  | V_type -> T_type
  | V_forall (name, param, body) ->
      T_forall (name, quote size param, quote (size + 1) (enter body (var size)))
  | V_lambda (name, body) ->
      T_lambda (name, quote (size + 1) (enter body (var size)))
  | V_neutral neutral -> quote_neutral size neutral

and quote_neutral size neutral =
  match neutral with
  | N_var level -> T_var (size - level - 1)
  | N_apply (funct, arg) -> T_apply (quote_neutral size funct, quote size arg)

(* A ≡ B, up to β and η *)
let rec equal size left right =
  match (left, right) with
  | V_type, V_type -> true
  | V_forall (_, left_param, left), V_forall (_, right_param, right) ->
      equal size left_param right_param
      && equal (size + 1) (enter left (var size)) (enter right (var size))
  | V_lambda (_, left), V_lambda (_, right) ->
      equal (size + 1) (enter left (var size)) (enter right (var size))
  (* M ≡ λx. M x *)
  | V_lambda (_, left), (V_neutral _ as right) ->
      equal (size + 1) (enter left (var size)) (apply right (var size))
  | (V_neutral _ as left), V_lambda (_, right) ->
      equal (size + 1) (apply left (var size)) (enter right (var size))
  | V_neutral left, V_neutral right -> equal_neutral size left right
  | (V_type | V_forall _ | V_lambda _ | V_neutral _), _ -> false

and equal_neutral size left right =
  match (left, right) with
  | N_var left, N_var right -> Int.equal left right
  | N_apply (left_funct, left_arg), N_apply (right_funct, right_arg) ->
      equal_neutral size left_funct right_funct && equal size left_arg right_arg
  | (N_var _ | N_apply _), _ -> false

(* printing *)

let rec show names term =
  match term with
  | T_type -> "Type"
  | T_var var -> List.nth names var
  | T_forall (name, param, body) ->
      let name = pick names name in
      Printf.sprintf "(%s : %s) → %s" name (show names param)
        (show (name :: names) body)
  | T_lambda (name, body) ->
      let name = pick names name in
      Printf.sprintf "λ%s. %s" name (show (name :: names) body)
  | T_apply (funct, arg) -> show_funct names funct ^ " " ^ show_atom names arg
  | T_let (name, annot, arg, body) ->
      let new_name = pick names name in
      Printf.sprintf "%s : %s = %s; %s" new_name (show names annot)
        (show names arg)
        (show (new_name :: names) body)
  | T_annot (term, annot) ->
      Printf.sprintf "(%s : %s)" (show names term) (show names annot)

and show_funct names term =
  match term with T_apply _ -> show names term | _ -> show_atom names term

and show_atom names term =
  match term with
  | T_type | T_var _ | T_annot _ -> show names term
  | T_forall _ | T_lambda _ | T_apply _ | T_let _ -> "(" ^ show names term ^ ")"

and pick names name =
  match List.mem name names with
  | true -> pick names (name ^ "′")
  | false -> name

(* Γ, the env has a value for each variable, itself when it is not a let *)
type context = {
  size : int;
  names : name list;
  types : value list;
  env : value list;
}

let empty = { size = 0; names = []; types = []; env = [] }

let define ctx name type_ value =
  {
    size = ctx.size + 1;
    names = pick ctx.names name :: ctx.names;
    types = type_ :: ctx.types;
    env = value :: ctx.env;
  }

let bind ctx name type_ = define ctx name type_ (var ctx.size)
let show_value ctx value = show ctx.names (quote ctx.size value)

(* Γ |- M ⇒ A *)
let rec infer ctx term =
  match term with
  | T_type -> V_type
  | T_var var -> List.nth ctx.types var
  | T_forall (name, param, body) ->
      check ctx param V_type;
      check (bind ctx name (eval ctx.env param)) body V_type;
      V_type
  | T_apply (funct, arg) -> (
      match infer ctx funct with
      | V_forall (_name, param, body) ->
          check ctx arg param;
          enter body (eval ctx.env arg)
      | type_ -> error ("not a function, it has type " ^ show_value ctx type_))
  | T_let (name, annot, arg, body) ->
      infer (check_let ctx name annot arg) body
  | T_annot (term, annot) ->
      check ctx annot V_type;
      let annot = eval ctx.env annot in
      check ctx term annot;
      annot
  | T_lambda _ -> error "cannot infer a λ, it needs an annotation"

(* Γ |- M ⇐ A *)
and check ctx term expected =
  match (term, expected) with
  | T_lambda (name, body), V_forall (_name, param, body_type) ->
      check (bind ctx name param) body (enter body_type (var ctx.size))
  | T_let (name, annot, arg, body), _ ->
      check (check_let ctx name annot arg) body expected
  | _, _ -> (
      let received = infer ctx term in
      match equal ctx.size received expected with
      | true -> ()
      | false ->
          error
            (Printf.sprintf "expected %s, received %s" (show_value ctx expected)
               (show_value ctx received)))

and check_let ctx name annot arg =
  check ctx annot V_type;
  let annot = eval ctx.env annot in
  check ctx arg annot;
  define ctx name annot (eval ctx.env arg)

(* a surface syntax with names, just to make the examples readable *)

type source = name list -> term

let v name : source =
 fun names ->
  let rec index names =
    match names with
    | [] -> failwith ("unbound variable " ^ name)
    | head :: names -> if String.equal head name then 0 else 1 + index names
  in
  T_var (index names)

let type_ : source = fun _names -> T_type

let pi name param body : source =
 fun names -> T_forall (name, param names, body (name :: names))

let ( @-> ) param body = pi "_" param body
let ( @=> ) name body : source = fun names -> T_lambda (name, body (name :: names))
let ( $ ) funct arg : source = fun names -> T_apply (funct names, arg names)

let def name annot arg body : source =
 fun names -> T_let (name, annot names, arg names, body (name :: names))

let ( @: ) term annot : source = fun names -> T_annot (term names, annot names)

(* examples *)

(* (A : Type) → (A → A) → A → A *)
let nat = pi "A" type_ ((v "A" @-> v "A") @-> (v "A" @-> v "A"))

let numeral n =
  let rec body n = match n with 0 -> v "z" | n -> v "s" $ body (n - 1) in
  "A" @=> ("s" @=> ("z" @=> body n))

let prelude body =
  def "Nat" type_ nat
  @@ def "add"
       (v "Nat" @-> (v "Nat" @-> v "Nat"))
       ("m"
       @=> ("n"
           @=> ("A"
               @=> ("s"
                   @=> ("z"
                       @=> (v "m" $ v "A" $ v "s"
                           $ (v "n" $ v "A" $ v "s" $ v "z")))))))
  (* x equals y when everything true about x is true about y *)
  @@ def "Eq"
       (pi "A" type_ (v "A" @-> (v "A" @-> type_)))
       ("A"
       @=> ("x"
           @=> ("y"
               @=> pi "P" (v "A" @-> type_)
                     ((v "P" $ v "x") @-> (v "P" $ v "y")))))
  @@ def "refl"
       (pi "A" type_ (pi "x" (v "A") (v "Eq" $ v "A" $ v "x" $ v "x")))
       ("A" @=> ("x" @=> ("P" @=> ("p" @=> v "p"))))
  @@ body

let failed = ref false

let expect name received expected =
  match String.equal received expected with
  | true -> Printf.printf "ok    %s\n        %s\n" name received
  | false ->
      failed := true;
      Printf.printf "FAIL  %s\n        %s\n        expected %s\n" name received
        expected

let typed name source expected =
  let received =
    match infer empty (source []) with
    | type_ -> show_value empty type_
    | exception Type_error message -> "error: " ^ message
  in
  expect name received expected

let eq_nat left right = v "Eq" $ v "Nat" $ left $ right

let () =
  let id_type = pi "A" type_ (v "A" @-> v "A") in
  let id = "A" @=> ("x" @=> v "x") in
  typed "id : (A : Type) → A → A" (id @: id_type) "(A : Type) → (_ : A) → A";
  typed "id applied to its own type and to itself"
    (def "id" id_type id (v "id" $ id_type $ v "id"))
    "(A : Type) → (_ : A) → A";
  (* the annotation is only equal to the type of refl after computing *)
  let accepted name annot term =
    typed name (prelude (def "proof" annot term type_)) "Type"
  in
  accepted "refl Nat 4 : Eq Nat (add 2 2) 4"
    (eq_nat (v "add" $ numeral 2 $ numeral 2) (numeral 4))
    (v "refl" $ v "Nat" $ numeral 4);
  accepted "sym : Eq A x y → Eq A y x"
    (pi "A" type_
       (pi "x" (v "A")
          (pi "y" (v "A")
             ((v "Eq" $ v "A" $ v "x" $ v "y")
             @-> (v "Eq" $ v "A" $ v "y" $ v "x")))))
    ("A"
    @=> ("x"
        @=> ("y"
            @=> ("eq"
                @=> (v "eq"
                    $ ("z" @=> (v "Eq" $ v "A" $ v "z" $ v "x"))
                    $ (v "refl" $ v "A" $ v "x"))))));
  accepted "0 + n = n, for any n"
    (pi "n" (v "Nat") (eq_nat (v "add" $ numeral 0 $ v "n") (v "n")))
    ("n" @=> (v "refl" $ v "Nat" $ v "n"));
  typed "λA. λx. A : (A : Type) → A → A"
    (("A" @=> ("x" @=> v "A")) @: id_type)
    "error: expected A, received Type";
  typed "λx. x" ("x" @=> v "x") "error: cannot infer a λ, it needs an annotation";
  typed "Type Type" (type_ $ type_) "error: not a function, it has type Type";
  (* 2 + 2 = 5 *)
  let false_proof =
    prelude
      (def "proof"
         (eq_nat (v "add" $ numeral 2 $ numeral 2) (numeral 5))
         (v "refl" $ v "Nat" $ numeral 5)
         type_)
  in
  let rejected =
    match infer empty (false_proof []) with
    | _type -> "accepted"
    | exception Type_error _message -> "rejected"
  in
  expect "refl Nat 5 : Eq Nat (add 2 2) 5" rejected "rejected";
  if !failed then exit 1

(*
  Multi types, also called non-idempotent intersection types.

  An argument is typed once for each use, so a typing derivation knows how
  many steps head reduction takes, and how big the head normal form is.
  Here the derivation is built backwards from the normal form, and a checker
  that never reduces anything reads the two numbers from it.

  The system is the one for head evaluation of Accattoli, Graham-Lengrand
  and Kesner, without atomic types. The rules are in multi.md.
  Run with: ocaml multi.ml
*)

type term =
  (* de Bruijn index *)
  | Var of int
  (* λ. M *)
  | Lam of term
  (* M N *)
  | App of term * term

(* head reduction *)

(* add d to the free variables, c counts the λ passed *)
let rec shift d c term =
  match term with
  | Var n -> Var (if n < c then n else n + d)
  | Lam body -> Lam (shift d (c + 1) body)
  | App (funct, arg) -> App (shift d c funct, shift d c arg)

(* M [k := N], for the body of a redex *)
let rec subst k term arg =
  match term with
  | Var n when n = k -> shift k 0 arg
  | Var n -> Var (if n > k then n - 1 else n)
  | Lam body -> Lam (subst (k + 1) body arg)
  | App (funct, a) -> App (subst k funct arg, subst k a arg)

(* one head step, None on a head normal form *)
let rec step term =
  match term with
  | Var _ -> None
  | Lam body -> Option.map (fun b -> Lam b) (step body)
  | App (Lam body, arg) -> Some (subst 0 body arg)
  | App (funct, arg) -> Option.map (fun f -> App (f, arg)) (step funct)

(* the terms before the head normal form, last one first, and the normal form *)
let reduce fuel term =
  let rec go fuel before term =
    match step term with
    | None -> Some (before, term)
    | Some next ->
        if fuel = 0 then None else go (fuel - 1) (term :: before) next
  in
  go fuel [] term

(* head size, arguments do not count *)
let rec size term =
  match term with
  | Var _ -> 0
  | Lam body -> 1 + size body
  | App (funct, _) -> 1 + size funct

(* types *)

type ty =
  (* the two tight constants *)
  | Neutral
  | Abs
  (* M → A, where M is a multiset, kept as a sorted list *)
  | Arrow of ty list * ty

let rec canon ty =
  match ty with
  | Neutral | Abs -> ty
  | Arrow (args, result) ->
      Arrow (List.sort compare (List.map canon args), canon result)

(* a derivation says which rule, the term says where *)
type derivation =
  (* x : [A] ⊢ x : A *)
  | Ax of ty
  (* a λ that reduction consumes *)
  | Fun_b of derivation
  (* a λ that stays in the normal form *)
  | Fun_r of derivation
  (* the list is the rule "many", one derivation of the argument for each use *)
  | App_b of derivation * derivation list
  (* an application that stays, its argument is not typed *)
  | App_r of derivation

(* the checker *)

(* the context lists the multiset of each index, missing ones are empty *)
type judgement = { context : ty list list; b : int; r : int; ty : ty }

let rec union left right =
  match (left, right) with
  | [], context | context, [] -> context
  | m :: left, n :: right -> List.merge compare m n :: union left right

let split context =
  match context with
  | [] -> ([], [])
  | m :: rest -> (m, rest)

let is_tight ty = ty = Neutral || ty = Abs

exception Wrong of string

let rec check term derivation =
  match (term, derivation) with
  | Var n, Ax ty ->
      let ty = canon ty in
      let context = List.init (n + 1) (fun i -> if i = n then [ ty ] else []) in
      { context; b = 0; r = 0; ty }
  | Lam body, Fun_b d ->
      let j = check body d in
      let m, context = split j.context in
      { context; b = j.b + 1; r = j.r; ty = Arrow (m, j.ty) }
  | Lam body, Fun_r d ->
      let j = check body d in
      let m, context = split j.context in
      if not (is_tight j.ty) then raise (Wrong "fun_r: the body is not tight");
      if not (List.for_all is_tight m) then
        raise (Wrong "fun_r: the variable is not tight");
      { context; b = j.b; r = j.r + 1; ty = Abs }
  | App (funct, arg), App_b (d, ds) -> (
      let j = check funct d in
      let args = List.map (check arg) ds in
      match j.ty with
      | Arrow (m, result) ->
          if List.sort compare (List.map (fun a -> a.ty) args) <> m then
            raise (Wrong "app_b: the argument does not match");
          List.fold_left
            (fun sum a ->
              { sum with context = union sum.context a.context;
                         b = sum.b + a.b; r = sum.r + a.r })
            { j with b = j.b + 1; ty = result }
            args
      | Neutral | Abs -> raise (Wrong "app_b: not a function"))
  | App (funct, _), App_r d ->
      let j = check funct d in
      if j.ty <> Neutral then raise (Wrong "app_r: the function is not neutral");
      { j with r = j.r + 1 }
  | _ -> raise (Wrong "the rule does not fit the term")

(* tight means that the type and the whole context are tight *)
let tight j = is_tight j.ty && List.for_all (List.for_all is_tight) j.context

(* building derivations *)

(* every head normal form has a tight one *)
let rec normal term =
  match term with
  | Var _ -> Ax Neutral
  | Lam body -> Fun_r (normal body)
  | App (funct, _) -> App_r (normal funct)

let wrong () = failwith "this derivation does not belong to this term"

(*
  Anti-substitution: cut a derivation of M [k := N] into one of M, and one
  of N for each place where the variable was used.
*)
let rec cut k body arg d =
  match (body, d) with
  | Var n, _ when n = k -> (Ax (check arg d).ty, [ d ])
  | Var _, Ax _ -> (d, [])
  | Lam body, Fun_b d ->
      let d, uses = cut (k + 1) body arg d in
      (Fun_b d, uses)
  | Lam body, Fun_r d ->
      let d, uses = cut (k + 1) body arg d in
      (Fun_r d, uses)
  | App (funct, a), App_b (d, ds) ->
      let d, uses = cut k funct arg d in
      let parts = List.map (cut k a arg) ds in
      (App_b (d, List.map fst parts), uses @ List.concat_map snd parts)
  | App (funct, _), App_r d ->
      let d, uses = cut k funct arg d in
      (App_r d, uses)
  | _ -> wrong ()

(* subject expansion: term steps to a term typed by d, so type term *)
let rec expand term d =
  match (term, d) with
  | App (Lam body, arg), _ ->
      let d, uses = cut 0 body arg d in
      App_b (Fun_b d, uses)
  | Lam body, Fun_b d -> Fun_b (expand body d)
  | Lam body, Fun_r d -> Fun_r (expand body d)
  | App (funct, _), App_b (d, ds) -> App_b (expand funct d, ds)
  | App (funct, _), App_r d -> App_r (expand funct d)
  | _ -> wrong ()

type result = { steps : int; head_size : int; judgement : judgement }

(* reduce, build the derivation from the end to the start, check it *)
let run fuel term =
  match reduce fuel term with
  | None -> None
  | Some (before, last) ->
      let d = List.fold_left (fun d t -> expand t d) (normal last) before in
      Some
        { steps = List.length before; head_size = size last;
          judgement = check term d }

(* what the theorems say about a head normal form and the derivation *)
let agrees term res =
  let j = res.judgement in
  let rec neutral t =
    match t with
    | Var _ -> true
    | Lam _ -> false
    | App (funct, _) -> neutral funct
  in
  match reduce res.steps term with
  | None -> false
  | Some (_, last) ->
      tight j && j.b = 2 * res.steps && j.r = res.head_size
      && j.ty = (if neutral last then Neutral else Abs)

(* all terms with n symbols under d binders *)
let terms =
  let table = Hashtbl.create 100 in
  let rec make n d =
    match Hashtbl.find_opt table (n, d) with
    | Some found -> found
    | None ->
        let variables = if n = 1 then List.init d (fun i -> Var i) else [] in
        let lambdas =
          if n > 1 then List.map (fun t -> Lam t) (make (n - 1) (d + 1)) else []
        in
        let applications =
          List.concat_map
            (fun i ->
              let args = make (n - 1 - i) d in
              List.concat_map
                (fun f -> List.map (fun a -> App (f, a)) args)
                (make i d))
            (List.init (max 0 (n - 2)) (fun i -> i + 1))
        in
        let found = variables @ lambdas @ applications in
        Hashtbl.add table (n, d) found;
        found
  in
  make

(* examples *)

let ( $ ) funct arg = App (funct, arg)
let lam body = Lam body
let v index = Var index

let id = lam (v 0)
let k = lam (lam (v 1))
let delta = lam (v 0 $ v 0)
let omega = delta $ delta

(* λf. λx. f (f ... x) *)
let church n =
  let rec body n = match n with 0 -> v 0 | n -> v 1 $ body (n - 1) in
  lam (lam (body n))

(* Turing's fixed point combinator *)
let theta =
  let half = lam (lam (v 0 $ (v 1 $ v 1 $ v 0))) in
  half $ half

let failed = ref false

let report name passed =
  if not passed then failed := true;
  Printf.printf "%s  %s\n" (if passed then "ok  " else "FAIL") name

(* the expected steps and head size, and the derivation has to agree *)
let example name term steps head_size =
  match run 10_000 term with
  | None -> report (name ^ ": no head normal form") false
  | Some res ->
      report
        (Printf.sprintf "(b, r) = (%d, %d)  %s" res.judgement.b res.judgement.r
           name)
        (res.steps = steps && res.head_size = head_size && agrees term res)

let rejects name term d =
  report ("rejects " ^ name)
    (match check term d with _ -> false | exception Wrong _ -> true)

let survey free max_symbols =
  let tried = ref 0 and typed = ref 0 and bad = ref 0 in
  let steps = ref 0 in
  for n = 1 to max_symbols do
    List.iter
      (fun term ->
        incr tried;
        match run 100 term with
        | None -> ()
        | Some res ->
            incr typed;
            steps := max !steps res.steps;
            if not (agrees term res) then incr bad)
      (terms n free)
  done;
  report
    (Printf.sprintf
       "%d free, ≤ %d symbols: %d terms, %d with a head normal form in 100 \
        steps, %d disagree, longest %d steps"
       free max_symbols !tried !typed !bad !steps)
    (!typed > 0 && !bad = 0)

let () =
  example "I" id 0 1;
  example "I I" (id $ id) 1 1;
  example "δ I" (delta $ id) 2 1;
  (* the example of the paper, (λy. (λx. x y) y) I *)
  example "(λy. (λx. x y) y) I" (lam (lam (v 0 $ v 1) $ v 0) $ id) 3 1;
  (* an argument that is never used is never typed, even Ω *)
  example "K I Ω" (k $ id $ omega) 2 1;
  example "x Ω Ω" (v 0 $ omega $ omega) 0 2;
  example "Θ (K I)" (theta $ (k $ id)) 4 1;
  (* towers of Church numerals, many more steps than symbols *)
  example "2 2 2 I" (church 2 $ church 2 $ church 2 $ id) 59 1;
  example "3 2 2 I" (church 3 $ church 2 $ church 2 $ id) 973 1;

  (* δ I by hand: x is used twice, so I is typed twice, in two ways *)
  let arrow = Arrow ([ Abs ], Abs) in
  let by_hand =
    App_b
      ( Fun_b (App_b (Ax arrow, [ Ax Abs ])),
        [ Fun_b (Ax Abs); Fun_r (Ax Abs) ] )
  in
  let j = check (delta $ id) by_hand in
  report "(b, r) = (4, 1)  δ I, written by hand"
    (tight j && j.b = 4 && j.r = 1 && j.ty = Abs);

  rejects "I typed once in δ I" (delta $ id)
    (App_b (Fun_b (App_b (Ax arrow, [ Ax Abs ])), [ Fun_b (Ax Abs) ]));
  rejects "a body that is not tight under fun_r" k (Fun_r (Fun_b (Ax Abs)));
  rejects "a variable that is not tight under fun_r" delta
    (Fun_r (App_b (Ax arrow, [ Ax Abs ])));
  rejects "app_r on a λ" (id $ id) (App_r (Fun_r (Ax Neutral)));
  report "Ω has no head normal form in 1000 steps" (run 1000 omega = None);

  survey 0 12;
  survey 2 9;
  if !failed then exit 1

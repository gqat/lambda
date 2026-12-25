(*
  Simply typed λ-calculus with bidirectional type checking.

  Types flow in two directions:

    Γ ⊢ M ⇒ A    infer (synthesize) the type of M
    Γ ⊢ M ⇐ A    check M against a known type A

  Lambdas have no parameter annotation, so they are only checked,
  never inferred. An annotation (M : A) switches from checking back
  to inference. The rules are in stlc.md. Run with: ocaml stlc.ml
*)

type var = string

type ty =
  (* 𝔹 *)
  | Ty_bool
  (* A → B *)
  | Ty_arrow of ty * ty

type term =
  (* x *)
  | T_var of var
  (* λx. M *)
  | T_lambda of var * term
  (* M N *)
  | T_apply of term * term
  (* (M : A) *)
  | T_annot of term * ty
  (* true *)
  | T_true
  (* false *)
  | T_false
  (* if M then N else L *)
  | T_if of term * term * term

type ctx = (var * ty) list

exception Type_error of string

let error message = raise (Type_error message)

let rec show_ty ty =
  match ty with
  | Ty_bool -> "𝔹"
  | Ty_arrow (param, ret) ->
      let param =
        match param with
        | Ty_arrow _ -> "(" ^ show_ty param ^ ")"
        | Ty_bool -> show_ty param
      in
      param ^ " → " ^ show_ty ret

let rec lookup ctx var =
  match ctx with
  | [] -> error ("unbound variable " ^ var)
  | (head, ty) :: ctx -> (
      match String.equal head var with true -> ty | false -> lookup ctx var)

(* Γ ⊢ M ⇒ A *)
let rec infer ctx term =
  match term with
  | T_var var -> lookup ctx var
  | T_true | T_false -> Ty_bool
  | T_annot (body, ty) ->
      check ctx body ty;
      ty
  | T_apply (funct, arg) -> (
      match infer ctx funct with
      | Ty_arrow (param, ret) ->
          check ctx arg param;
          ret
      | ty -> error ("expected arrow type, got " ^ show_ty ty))
  | T_if (cond, then_, else_) ->
      check ctx cond Ty_bool;
      let ty = infer ctx then_ in
      check ctx else_ ty;
      ty
  | T_lambda _ -> error "cannot infer lambda, add a type annotation"

(* Γ ⊢ M ⇐ A *)
and check ctx term expected =
  match term with
  | T_lambda (var, body) -> (
      match expected with
      | Ty_arrow (param, ret) -> check ((var, param) :: ctx) body ret
      | ty -> error ("cannot check lambda against " ^ show_ty ty))
  | T_if (cond, then_, else_) ->
      check ctx cond Ty_bool;
      check ctx then_ expected;
      check ctx else_ expected
  | T_var _ | T_apply _ | T_annot _ | T_true | T_false -> (
      let received = infer ctx term in
      match received = expected with
      | true -> ()
      | false ->
          error
            ("type mismatch: expected " ^ show_ty expected ^ ", got "
           ^ show_ty received))

(* examples *)

let v var = T_var var
let ( @=> ) var body = T_lambda (var, body)
let ( $ ) funct arg = T_apply (funct, arg)
let ( @: ) term ty = T_annot (term, ty)
let ( @-> ) param ret = Ty_arrow (param, ret)
let bool = Ty_bool
let if_ cond then_ else_ = T_if (cond, then_, else_)
let failed = ref false

let accept name term expected =
  match show_ty (infer [] term) with
  | received when String.equal received expected ->
      Printf.printf "ok    %s  ⇒  %s\n" name received
  | received ->
      failed := true;
      Printf.printf "FAIL  %s  ⇒  %s, expected %s\n" name received expected
  | exception Type_error message ->
      failed := true;
      Printf.printf "FAIL  %s  error: %s, expected %s\n" name message expected

let reject name term expected =
  match show_ty (infer [] term) with
  | received ->
      failed := true;
      Printf.printf "FAIL  %s  ⇒  %s, expected error: %s\n" name received
        expected
  | exception Type_error message when String.equal message expected ->
      Printf.printf "ok    %s  ✗  %s\n" name message
  | exception Type_error message ->
      failed := true;
      Printf.printf "FAIL  %s  error: %s, expected error: %s\n" name message
        expected

let () =
  let id_bool = ("x" @=> v "x") @: (bool @-> bool) in
  let not_ = ("x" @=> if_ (v "x") T_false T_true) @: (bool @-> bool) in
  let and_ =
    ("x" @=> ("y" @=> if_ (v "x") (v "y") T_false)) @: (bool @-> bool @-> bool)
  in
  let twice =
    ("f" @=> ("x" @=> (v "f" $ (v "f" $ v "x"))))
    @: ((bool @-> bool) @-> bool @-> bool)
  in
  let choose =
    ("b" @=> if_ (v "b") ("x" @=> v "x") ("x" @=> if_ (v "x") T_false T_true))
    @: (bool @-> bool @-> bool)
  in
  let shadow = ("x" @=> ("x" @=> v "x")) @: ((bool @-> bool) @-> bool @-> bool) in

  (* accepted *)
  accept "true" T_true "𝔹";
  accept "(λx. x : 𝔹 → 𝔹)" id_bool "𝔹 → 𝔹";
  accept "(λx. x : 𝔹 → 𝔹) true" (id_bool $ T_true) "𝔹";
  accept "not" not_ "𝔹 → 𝔹";
  accept "and" and_ "𝔹 → 𝔹 → 𝔹";
  accept "and true false" (and_ $ T_true $ T_false) "𝔹";
  accept "twice" twice "(𝔹 → 𝔹) → 𝔹 → 𝔹";
  (* argument λ needs no annotation because twice gives it one *)
  accept "twice (λx. if x then false else true) true"
    (twice $ ("x" @=> if_ (v "x") T_false T_true) $ T_true)
    "𝔹";
  (* checking pushes the expected arrow type into both branches of if *)
  accept "choose" choose "𝔹 → 𝔹 → 𝔹";
  (* inner x : 𝔹 shadows outer x : 𝔹 → 𝔹 *)
  accept "(λx. λx. x : (𝔹 → 𝔹) → 𝔹 → 𝔹)" shadow "(𝔹 → 𝔹) → 𝔹 → 𝔹";

  (* rejected *)
  reject "λx. x x  (at (𝔹 → 𝔹) → 𝔹)"
    (("x" @=> (v "x" $ v "x")) @: ((bool @-> bool) @-> bool))
    "type mismatch: expected 𝔹, got 𝔹 → 𝔹";
  reject "λx. x x  (unannotated)" ("x" @=> (v "x" $ v "x"))
    "cannot infer lambda, add a type annotation";
  reject "true false" (T_true $ T_false) "expected arrow type, got 𝔹";
  reject "(λx. x) true" (("x" @=> v "x") $ T_true)
    "cannot infer lambda, add a type annotation";
  reject "(λx. x : 𝔹)" (("x" @=> v "x") @: bool)
    "cannot check lambda against 𝔹";
  reject "x" (v "x") "unbound variable x";
  reject "if not then true else false" (if_ not_ T_true T_false)
    "type mismatch: expected 𝔹, got 𝔹 → 𝔹";
  reject "if true then true else not" (if_ T_true T_true not_)
    "type mismatch: expected 𝔹, got 𝔹 → 𝔹";
  reject "not not" (not_ $ not_) "type mismatch: expected 𝔹, got 𝔹 → 𝔹";
  if !failed then exit 1

(*
  System F: polymorphic λ-calculus with universal types.

    Λ. M        abstract over a type variable
    M [A]       instantiate a ∀-type with A

  Type variables use de Bruijn indices (0 is the closest ∀ or Λ),
  so α-equivalent ∀-types compare directly with =.
  Going under Λ shifts every type in the term context by +1,
  otherwise outer type variables would be captured by the new Λ.
  The rules are in system_f.md. Run with: ocaml system_f.ml
*)

(* counts from the closest ∀ or Λ *)
type index = int

(* counts from the outermost λ, used by NbE after erasure *)
type level = int

type var = string

type ty =
  (* α *)
  | Ty_var of index
  (* A → B *)
  | Ty_arrow of ty * ty
  (* ∀. A *)
  | Ty_forall of ty

type term =
  (* x *)
  | T_var of var
  (* λx : A. M *)
  | T_lambda of var * ty * term
  (* M N *)
  | T_apply of term * term
  (* Λ. M *)
  | T_tlambda of term
  (* M [A] *)
  | T_tapply of term * ty

type ctx = (var * ty) list

exception Type_error of string

let error message = raise (Type_error message)

let rec show_ty ty =
  match ty with
  | Ty_var var -> string_of_int var
  | Ty_forall body -> "∀. " ^ show_ty body
  | Ty_arrow (param, ret) ->
      let param =
        match param with
        | Ty_arrow _ | Ty_forall _ -> "(" ^ show_ty param ^ ")"
        | Ty_var _ -> show_ty param
      in
      param ^ " → " ^ show_ty ret

(* ↑ᵈ A, everything below cutoff is bound inside A *)
let rec ty_shift ~by ~cutoff ty =
  match ty with
  | Ty_var var -> (
      match var >= cutoff with
      | true -> Ty_var (var + by)
      | false -> Ty_var var)
  | Ty_arrow (param, ret) ->
      Ty_arrow (ty_shift ~by ~cutoff param, ty_shift ~by ~cutoff ret)
  | Ty_forall body -> Ty_forall (ty_shift ~by ~cutoff:(cutoff + 1) body)

(* A[0 ≔ B], the outermost ∀ is removed so free variables above it drop by 1 *)
let instantiate arg body =
  let rec subst depth ty =
    match ty with
    | Ty_var var -> (
        match Int.compare var depth with
        | 0 -> ty_shift ~by:depth ~cutoff:0 arg
        | order when order > 0 -> Ty_var (var - 1)
        | _ -> Ty_var var)
    | Ty_arrow (param, ret) -> Ty_arrow (subst depth param, subst depth ret)
    | Ty_forall body -> Ty_forall (subst (depth + 1) body)
  in
  subst 0 body

(* Δ ⊢ A *)
let rec wf_ty depth ty =
  match ty with
  | Ty_var var -> (
      match var >= 0 && var < depth with
      | true -> ()
      | false -> error ("unbound type variable " ^ string_of_int var))
  | Ty_arrow (param, ret) ->
      wf_ty depth param;
      wf_ty depth ret
  | Ty_forall body -> wf_ty (depth + 1) body

let rec lookup ctx var =
  match ctx with
  | [] -> error ("unbound variable " ^ var)
  | (head, ty) :: ctx -> (
      match String.equal head var with true -> ty | false -> lookup ctx var)

(* ↑¹ Γ, needed when entering Λ so outer type variables are not captured *)
let shift_ctx ctx =
  List.map (fun (var, ty) -> (var, ty_shift ~by:1 ~cutoff:0 ty)) ctx

(* Δ; Γ ⊢ M : A *)
let rec infer depth ctx term =
  match term with
  | T_var var -> lookup ctx var
  | T_lambda (var, param, body) ->
      wf_ty depth param;
      let ret = infer depth ((var, param) :: ctx) body in
      Ty_arrow (param, ret)
  | T_apply (funct, arg) -> (
      match infer depth ctx funct with
      | Ty_arrow (param, ret) -> (
          let received = infer depth ctx arg in
          match received = param with
          | true -> ret
          | false ->
              error
                ("type mismatch: expected " ^ show_ty param ^ ", got "
               ^ show_ty received))
      | ty -> error ("expected arrow type, got " ^ show_ty ty))
  | T_tlambda body -> Ty_forall (infer (depth + 1) (shift_ctx ctx) body)
  | T_tapply (funct, arg) -> (
      wf_ty depth arg;
      match infer depth ctx funct with
      | Ty_forall body -> instantiate arg body
      | ty -> error ("expected ∀ type, got " ^ show_ty ty))

(* type erasure and normalization by evaluation, as in nbe.ml *)

type uterm =
  (* n *)
  | U_var of index
  (* λ. M *)
  | U_lambda of uterm
  (* M N *)
  | U_apply of uterm * uterm

type value =
  (* λ. M, with its environment *)
  | V_lambda of env * uterm
  (* stuck, waiting for the head variable *)
  | V_neutral of neutral

and neutral =
  (* x *)
  | N_var of level
  (* n V *)
  | N_apply of neutral * value

and env = value list

let rec erase vars term =
  match term with
  | T_var var ->
      let rec index vars =
        match vars with
        | [] -> failwith ("erase: unbound variable " ^ var)
        | head :: vars -> (
            match String.equal head var with
            | true -> 0
            | false -> 1 + index vars)
      in
      U_var (index vars)
  | T_lambda (var, _ty, body) -> U_lambda (erase (var :: vars) body)
  | T_apply (funct, arg) -> U_apply (erase vars funct, erase vars arg)
  | T_tlambda body -> erase vars body
  | T_tapply (funct, _ty) -> erase vars funct

let rec eval env term =
  match term with
  | U_var var -> List.nth env var
  | U_lambda body -> V_lambda (env, body)
  | U_apply (funct, arg) ->
      let funct = eval env funct in
      let arg = eval env arg in
      apply funct arg

and apply funct arg =
  match funct with
  | V_lambda (env, body) -> eval (arg :: env) body
  | V_neutral funct -> V_neutral (N_apply (funct, arg))

let rec quote size value =
  match value with
  | V_lambda _ ->
      let var = V_neutral (N_var size) in
      U_lambda (quote (size + 1) (apply value var))
  | V_neutral neutral -> quote_neutral size neutral

and quote_neutral size neutral =
  match neutral with
  | N_var level -> U_var (size - level - 1)
  | N_apply (funct, arg) -> U_apply (quote_neutral size funct, quote size arg)

let run term = quote 0 (eval [] (erase [] term))

(* examples *)

let v var = T_var var
let tv index = Ty_var index
let forall body = Ty_forall body
let tlam body = T_tlambda body
let lam var ty body = T_lambda (var, ty, body)
let ( @-> ) param ret = Ty_arrow (param, ret)
let ( $ ) funct arg = T_apply (funct, arg)
let ( $$ ) funct arg = T_tapply (funct, arg)
let failed = ref false

let accept name term expected =
  match show_ty (infer 0 [] term) with
  | received when String.equal received expected ->
      Printf.printf "ok    %s  :  %s\n" name received
  | received ->
      failed := true;
      Printf.printf "FAIL  %s  :  %s, expected %s\n" name received expected
  | exception Type_error message ->
      failed := true;
      Printf.printf "FAIL  %s  error: %s, expected %s\n" name message expected

let reject name term expected =
  match show_ty (infer 0 [] term) with
  | received ->
      failed := true;
      Printf.printf "FAIL  %s  :  %s, expected error: %s\n" name received
        expected
  | exception Type_error message when String.equal message expected ->
      Printf.printf "ok    %s  ✗  %s\n" name message
  | exception Type_error message ->
      failed := true;
      Printf.printf "FAIL  %s  error: %s, expected error: %s\n" name message
        expected

let eval_eq name left right =
  let passed = run left = run right in
  if not passed then failed := true;
  Printf.printf "%s  %s\n" (if passed then "ok  " else "FAIL") name

let () =
  (* polymorphic identity and impredicative instantiation *)
  let id_ty = forall (tv 0 @-> tv 0) in
  let id = tlam (lam "x" (tv 0) (v "x")) in
  let self_id = lam "x" id_ty (v "x" $$ id_ty $ v "x") in
  accept "id" id "∀. 0 → 0";
  accept "id [∀. 0 → 0]" (id $$ id_ty) "(∀. 0 → 0) → ∀. 0 → 0";
  accept "id [∀. 0 → 0] id" (id $$ id_ty $ id) "∀. 0 → 0";
  accept "λx : id. x [id] x" self_id "(∀. 0 → 0) → ∀. 0 → 0";
  eval_eq "id [∀. 0 → 0] id  =  id" (id $$ id_ty $ id) id;

  (* Church booleans: ∀α. α → α → α *)
  let bool_ty = forall (tv 0 @-> tv 0 @-> tv 0) in
  let c_true = tlam (lam "x" (tv 0) (lam "y" (tv 0) (v "x"))) in
  let c_false = tlam (lam "x" (tv 0) (lam "y" (tv 0) (v "y"))) in
  let c_not =
    lam "b" bool_ty
      (tlam
         (lam "x" (tv 0) (lam "y" (tv 0) (v "b" $$ tv 0 $ v "y" $ v "x"))))
  in
  let c_and =
    lam "a" bool_ty (lam "b" bool_ty (v "a" $$ bool_ty $ v "b" $ c_false))
  in
  accept "true" c_true "∀. 0 → 0 → 0";
  accept "false" c_false "∀. 0 → 0 → 0";
  accept "not" c_not "(∀. 0 → 0 → 0) → ∀. 0 → 0 → 0";
  accept "and" c_and "(∀. 0 → 0 → 0) → (∀. 0 → 0 → 0) → ∀. 0 → 0 → 0";
  eval_eq "not true  =  false" (c_not $ c_true) c_false;
  eval_eq "and true false  =  false" (c_and $ c_true $ c_false) c_false;
  eval_eq "and true true  =  true" (c_and $ c_true $ c_true) c_true;

  (* Church naturals: ∀α. (α → α) → α → α *)
  let nat_ty = forall ((tv 0 @-> tv 0) @-> tv 0 @-> tv 0) in
  let church n =
    let rec body n =
      match n with 0 -> v "x" | n -> v "f" $ body (n - 1)
    in
    tlam (lam "f" (tv 0 @-> tv 0) (lam "x" (tv 0) (body n)))
  in
  let succ =
    lam "n" nat_ty
      (tlam
         (lam "f" (tv 0 @-> tv 0)
            (lam "x" (tv 0) (v "f" $ (v "n" $$ tv 0 $ v "f" $ v "x")))))
  in
  let add =
    lam "m" nat_ty
      (lam "n" nat_ty
         (tlam
            (lam "f" (tv 0 @-> tv 0)
               (lam "x" (tv 0)
                  (v "m" $$ tv 0 $ v "f" $ (v "n" $$ tv 0 $ v "f" $ v "x"))))))
  in
  let mul =
    lam "m" nat_ty
      (lam "n" nat_ty
         (tlam
            (lam "f" (tv 0 @-> tv 0) (v "m" $$ tv 0 $ (v "n" $$ tv 0 $ v "f")))))
  in
  let exp =
    lam "m" nat_ty
      (lam "n" nat_ty (tlam (v "n" $$ (tv 0 @-> tv 0) $ (v "m" $$ tv 0))))
  in
  let nat_str = "∀. (0 → 0) → 0 → 0" in
  accept "0" (church 0) nat_str;
  accept "3" (church 3) nat_str;
  accept "succ" succ ("(" ^ nat_str ^ ") → " ^ nat_str);
  accept "add" add ("(" ^ nat_str ^ ") → (" ^ nat_str ^ ") → " ^ nat_str);
  accept "mul" mul ("(" ^ nat_str ^ ") → (" ^ nat_str ^ ") → " ^ nat_str);
  accept "exp" exp ("(" ^ nat_str ^ ") → (" ^ nat_str ^ ") → " ^ nat_str);
  eval_eq "succ 2  =  3" (succ $ church 2) (church 3);
  eval_eq "2 + 3  =  5" (add $ church 2 $ church 3) (church 5);
  eval_eq "2 × 3  =  6" (mul $ church 2 $ church 3) (church 6);
  eval_eq "2 ^ 3  =  8" (exp $ church 2 $ church 3) (church 8);

  (* context shifting under Λ: without ↑¹ Γ, both of these go wrong *)
  (* Λα. λx : α. Λβ. (λy : β. y) x  must fail; without ↑¹ Γ it passes as ∀α. α → ∀β. β *)
  reject "Λα. λx : α. Λβ. (λy : β. y) x"
    (tlam (lam "x" (tv 0) (tlam (lam "y" (tv 0) (v "y") $ v "x"))))
    "type mismatch: expected 0, got 1";
  (* Λα. λx : α. Λβ. (λy : α. y) x  must pass; without ↑¹ Γ it fails *)
  accept "Λα. λx : α. Λβ. (λy : α. y) x"
    (tlam (lam "x" (tv 0) (tlam (lam "y" (tv 1) (v "y") $ v "x"))))
    "∀. 0 → ∀. 1";
  (* Λα. λx : α. Λβ. λy : β. x  must refer to α (1), not β (0) *)
  accept "Λα. λx : α. Λβ. λy : β. x"
    (tlam (lam "x" (tv 0) (tlam (lam "y" (tv 0) (v "x")))))
    "∀. 0 → ∀. 0 → 1";

  (* shifting a ∀-type with both bound and free variables across Λ *)
  accept "Λα. λf : (∀β. β → α). Λγ. λx : γ. f [γ] x"
    (tlam
       (lam "f"
          (forall (tv 0 @-> tv 1))
          (tlam (lam "x" (tv 0) (v "f" $$ tv 0 $ v "x")))))
    "∀. (∀. 0 → 1) → ∀. 0 → 1";

  (* instantiating under a nested ∀ when the argument has free type variables *)
  accept "Λγ. λf : (∀α. ∀β. γ → α → β). f [∀δ. δ → γ]"
    (tlam
       (lam "f"
          (forall (forall (tv 2 @-> tv 1 @-> tv 0)))
          (v "f" $$ forall (tv 0 @-> tv 1))))
    "∀. (∀. ∀. 2 → 1 → 0) → ∀. 1 → (∀. 0 → 2) → 0";

  (* well-scopedness and type errors *)
  reject "λx : α₀. x  (unbound type var)" (lam "x" (tv 0) (v "x"))
    "unbound type variable 0";
  reject "id [α₀]  (unbound type var)" (id $$ tv 0) "unbound type variable 0";
  reject "Λ. λx : α₁. x  (out of range)" (tlam (lam "x" (tv 1) (v "x")))
    "unbound type variable 1";
  reject "id id  (missing type arg)" (id $ id)
    "expected arrow type, got ∀. 0 → 0";
  reject "(λx : id. x) [id]" (lam "x" id_ty (v "x") $$ id_ty)
    "expected ∀ type, got (∀. 0 → 0) → ∀. 0 → 0";
  if !failed then exit 1

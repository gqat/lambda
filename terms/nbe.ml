(*
  Normalization by evaluation.

  Do not rewrite the term, run it. Then read the answer back as a term.

    normalize M  =  quote (eval M)

  Terms use indices and values use levels, so a value can go under
  a new λ without any shifting. The rules are in nbe.md.
  Run with: ocaml nbe.ml
*)

(* counts from the closest λ *)
type index = int

(* counts from the outermost λ *)
type level = int

type term =
  (* n *)
  | T_var of index
  (* λ. M *)
  | T_lambda of term
  (* M N *)
  | T_apply of term * term

type value =
  (* λ. M, together with what M needs to run *)
  | V_lambda of env * term
  (* stuck, waiting for the head variable *)
  | V_neutral of neutral

and neutral =
  (* x *)
  | N_var of level
  (* n V *)
  | N_apply of neutral * value

and env = value list

let rec eval env term =
  match term with
  | T_var var -> List.nth env var
  | T_lambda body -> V_lambda (env, body)
  | T_apply (funct, arg) ->
      let funct = eval env funct in
      let arg = eval env arg in
      apply funct arg

and apply funct arg =
  match funct with
  | V_lambda (env, body) -> eval (arg :: env) body
  | V_neutral funct -> V_neutral (N_apply (funct, arg))

(* size is how many λ we are under *)
let rec quote size value =
  match value with
  | V_lambda _ ->
      (* go under the λ by applying it to a variable nobody has seen *)
      let var = V_neutral (N_var size) in
      T_lambda (quote (size + 1) (apply value var))
  | V_neutral neutral -> quote_neutral size neutral

and quote_neutral size neutral =
  match neutral with
  | N_var level -> T_var (size - level - 1)
  | N_apply (funct, arg) -> T_apply (quote_neutral size funct, quote size arg)

(* closed terms only, loops when evaluation does *)
let normalize term = quote 0 (eval [] term)

(* examples *)

let ( $ ) funct arg = T_apply (funct, arg)
let lam body = T_lambda body
let v index = T_var index

(* λf. λx. f (f ... x) *)
let church n =
  let rec body n = match n with 0 -> v 0 | n -> v 1 $ body (n - 1) in
  lam (lam (body n))

(* the inverse of church, only for normal forms *)
let to_int term =
  let rec count body =
    match body with
    | T_var 0 -> 0
    | T_apply (T_var 1, body) -> 1 + count body
    | _ -> failwith "to_int: not a numeral"
  in
  match term with
  | T_lambda (T_lambda body) -> count body
  | _ -> failwith "to_int: not a numeral"

(* λm. λn. λf. λx. m f (n f x) *)
let add = lam (lam (lam (lam (v 3 $ v 1 $ (v 2 $ v 1 $ v 0)))))

(* λm. λn. λf. m (n f) *)
let mul = lam (lam (lam (v 2 $ (v 1 $ v 0))))

(* λm. λn. n m *)
let exp = lam (lam (v 0 $ v 1))
let failed = ref false

let check name passed =
  if not passed then failed := true;
  Printf.printf "%s  %s\n" (if passed then "ok  " else "FAIL") name

let () =
  let id = lam (v 0) in
  let k = lam (lam (v 1)) in
  let s = lam (lam (lam (v 2 $ v 0 $ (v 1 $ v 0)))) in
  check "S K K  =  λx. x" (normalize (s $ k $ k) = id);
  (* evaluation alone stops at the λ, quote is what goes inside *)
  check "λx. (λy. y) x  =  λx. x" (normalize (lam (id $ v 0)) = id);
  (* a normal form is already done *)
  check "normalize 3  =  3" (normalize (church 3) = church 3);
  let int term = to_int (normalize term) in
  check "2 + 3  =  5" (int (add $ church 2 $ church 3) = 5);
  check "6 × 7  =  42" (int (mul $ church 6 $ church 7) = 42);
  check "2 ^ 10  =  1024" (int (exp $ church 2 $ church 10) = 1024);
  (* β only, η is not included *)
  let eta = lam (lam (v 1 $ v 0)) in
  check "λf. λx. f x  ≠  λf. f" (normalize eta <> normalize id);
  if !failed then exit 1

(*
  Substituting names naively changes the meaning of a term.

    (λx. λy. x) y  ⟶  λy. y     wrong, the free y was captured
    (λx. λy. x) y  ⟶  λy′. y    right, the bound y was renamed

  The rules are in capture.md. Run with: ocaml capture.ml
*)

module Names = Set.Make (String)

type var = string

type term =
  (* x *)
  | T_var of var
  (* λx. M *)
  | T_lambda of var * term
  (* M N *)
  | T_apply of term * term

let rec show term =
  match term with
  | T_var var -> var
  | T_lambda (var, body) -> "λ" ^ var ^ ". " ^ show body
  | T_apply (funct, arg) -> show_funct funct ^ " " ^ show_arg arg

and show_funct term =
  match term with
  | T_lambda _ -> "(" ^ show term ^ ")"
  | T_var _ | T_apply _ -> show term

and show_arg term =
  match term with
  | T_lambda _ | T_apply _ -> "(" ^ show term ^ ")"
  | T_var _ -> show term

(* y, y′, y′′ ... the first one that is not in avoid *)
let rec fresh avoid var =
  match Names.mem var avoid with
  | true -> fresh avoid (var ^ "′")
  | false -> var

(* M[x ≔ N], but it forgets to look at FV(N) *)
let rec subst_naive from to_ term =
  match term with
  | T_var var -> (
      match String.equal var from with true -> to_ | false -> T_var var)
  | T_apply (funct, arg) ->
      let funct = subst_naive from to_ funct in
      let arg = subst_naive from to_ arg in
      T_apply (funct, arg)
  | T_lambda (var, body) -> (
      match String.equal var from with
      | true -> T_lambda (var, body)
      | false ->
          let body = subst_naive from to_ body in
          T_lambda (var, body))

(* FV(M) *)
let rec free_vars term =
  match term with
  | T_var var -> Names.singleton var
  | T_lambda (var, body) -> Names.remove var (free_vars body)
  | T_apply (funct, arg) -> Names.union (free_vars funct) (free_vars arg)

(* M[x ≔ N] *)
let rec subst from to_ term =
  match term with
  | T_var var -> (
      match String.equal var from with true -> to_ | false -> T_var var)
  | T_apply (funct, arg) ->
      let funct = subst from to_ funct in
      let arg = subst from to_ arg in
      T_apply (funct, arg)
  | T_lambda (var, body) when String.equal var from -> T_lambda (var, body)
  | T_lambda (var, body) when not (Names.mem var (free_vars to_)) ->
      T_lambda (var, subst from to_ body)
  | T_lambda (var, body) ->
      let avoid = Names.add from (Names.union (free_vars body) (free_vars to_)) in
      let new_var = fresh avoid var in
      T_lambda (new_var, subst from to_ (subst var (T_var new_var) body))

(* one β step, leftmost-outermost, for a given notion of substitution *)
let rec step subst term =
  match term with
  | T_var _ -> None
  | T_apply (T_lambda (var, body), arg) -> Some (subst var arg body)
  | T_apply (funct, arg) -> (
      match step subst funct with
      | Some funct -> Some (T_apply (funct, arg))
      | None ->
          Option.map (fun arg -> T_apply (funct, arg)) (step subst arg))
  | T_lambda (var, body) ->
      Option.map (fun body -> T_lambda (var, body)) (step subst body)

(* loops when there is no normal form, such as (λx. x x) (λx. x x) *)
let rec normalize subst term =
  match step subst term with
  | Some term -> normalize subst term
  | None -> term

(* examples *)

let x = T_var "x"
let y = T_var "y"
let z = T_var "z"
let y' = T_var "y′"
let ( @=> ) var body = T_lambda (var, body)
let ( $ ) funct arg = T_apply (funct, arg)
let failed = ref false

let check name subst term expected =
  match show (normalize subst term) with
  | received when String.equal received expected ->
      Printf.printf "  ok    %s  ⟶*  %s\n" name received
  | received ->
      failed := true;
      Printf.printf "  FAIL  %s  ⟶*  %s, expected %s\n" name received expected

let example term ~naive ~right =
  print_endline (show term);
  check "naive" subst_naive term naive;
  check "right" subst term right

let () =
  (* nothing to capture, both agree *)
  example (("x" @=> ("y" @=> x)) $ z) ~naive:"λy. z" ~right:"λy. z";
  (* the inner x shadows the outer one *)
  example (("x" @=> ("x" @=> x)) $ y) ~naive:"λx. x" ~right:"λx. x";
  (* a constant function becomes the identity *)
  example (("x" @=> ("y" @=> x)) $ y) ~naive:"λy. y" ~right:"λy′. y";
  (* so the same program gives a different answer *)
  example (("x" @=> ("y" @=> x)) $ y $ z) ~naive:"z" ~right:"y";
  (* y′ is already taken by the body *)
  example
    (("x" @=> ("y" @=> (x $ y'))) $ y)
    ~naive:"λy. y y′" ~right:"λy′′. y y′";
  if !failed then exit 1

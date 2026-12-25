(*
  A bound variable does not need a name, only the distance to its λ.

    λx. λy. x  =  λ. λ. 1
    λa. λb. a  =  λ. λ. 1

  α-equivalence becomes plain equality and nothing can be captured.
  The price is shifting. The rules are in debruijn.md.
  Run with: ocaml debruijn.ml
*)

type index = int

type named =
  (* x *)
  | N_var of string
  (* λx. M *)
  | N_lambda of string * named
  (* M N *)
  | N_apply of named * named

type term =
  (* n *)
  | T_var of index
  (* λ. M *)
  | T_lambda of term
  (* M N *)
  | T_apply of term * term

(* the free variables are the ones in names, the closest one is 0 *)
let rec of_named names term =
  match term with
  | N_var name ->
      let rec index names =
        match names with
        | [] -> failwith ("of_named: unbound variable " ^ name)
        | head :: names -> (
            match String.equal head name with
            | true -> 0
            | false -> 1 + index names)
      in
      T_var (index names)
  | N_lambda (name, body) -> T_lambda (of_named (name :: names) body)
  | N_apply (funct, arg) -> T_apply (of_named names funct, of_named names arg)

let rec show term =
  match term with
  | T_var var -> string_of_int var
  | T_lambda body -> "λ. " ^ show body
  | T_apply (funct, arg) ->
      let funct =
        match funct with
        | T_lambda _ -> "(" ^ show funct ^ ")"
        | T_var _ | T_apply _ -> show funct
      in
      let arg =
        match arg with
        | T_var _ -> show arg
        | T_lambda _ | T_apply _ -> "(" ^ show arg ^ ")"
      in
      funct ^ " " ^ arg

(* ↑ᵈ M, everything below the cutoff is bound inside of M *)
let rec shift ~by ~cutoff term =
  match term with
  | T_var var -> (
      match var >= cutoff with true -> T_var (var + by) | false -> T_var var)
  | T_lambda body -> T_lambda (shift ~by ~cutoff:(cutoff + 1) body)
  | T_apply (funct, arg) ->
      T_apply (shift ~by ~cutoff funct, shift ~by ~cutoff arg)

(* M[n ≔ N], the binder of n is removed, so the ones above it go down by 1 *)
let rec subst from to_ term =
  match term with
  | T_var var -> (
      match Int.compare var from with
      | 0 -> shift ~by:from ~cutoff:0 to_
      | order when order > 0 -> T_var (var - 1)
      | _ -> T_var var)
  | T_lambda body -> T_lambda (subst (from + 1) to_ body)
  | T_apply (funct, arg) -> T_apply (subst from to_ funct, subst from to_ arg)

(* leftmost-outermost, loops when there is no normal form *)
let rec normalize term =
  match term with
  | T_var var -> T_var var
  | T_lambda body -> T_lambda (normalize body)
  | T_apply (funct, arg) -> (
      match head funct with
      | T_lambda body -> normalize (subst 0 arg body)
      | (T_var _ | T_apply _) as funct ->
          T_apply (normalize funct, normalize arg))

(* only enough to find out if there is a λ *)
and head term =
  match term with
  | T_var _ | T_lambda _ -> term
  | T_apply (funct, arg) -> (
      match head funct with
      | T_lambda body -> head (subst 0 arg body)
      | (T_var _ | T_apply _) as funct -> T_apply (funct, arg))

(* examples *)

let v name = N_var name
let ( @=> ) name body = N_lambda (name, body)
let ( $ ) funct arg = N_apply (funct, arg)
let failed = ref false

let check name received expected =
  match String.equal received expected with
  | true -> Printf.printf "ok    %s  =  %s\n" name received
  | false ->
      failed := true;
      Printf.printf "FAIL  %s  =  %s, expected %s\n" name received expected

let k = "x" @=> ("y" @=> v "x")
let s = "f" @=> ("g" @=> ("x" @=> (v "f" $ v "x" $ (v "g" $ v "x"))))
let two = "f" @=> ("x" @=> (v "f" $ (v "f" $ v "x")))

let () =
  let names = [ "y"; "z" ] in
  let term term = show (of_named names term) in
  let normal term = show (normalize (of_named names term)) in
  check "λx. λy. x" (term k) "λ. λ. 1";
  check "λa. λb. a" (term ("a" @=> ("b" @=> v "a"))) "λ. λ. 1";
  (* free variables, y is 0 and z is 1 *)
  check "y z" (term (v "y" $ v "z")) "0 1";
  (* the example from capture.ml, y is still y but now it is under a λ *)
  check "(λx. λy. x) y" (normal (k $ v "y")) "λ. 1";
  check "(λx. λy. x) y z" (normal (k $ v "y" $ v "z")) "0";
  check "S K K" (normal (s $ k $ k)) "λ. 0";
  check "2 2" (normal (two $ two)) "λ. λ. 1 (1 (1 (1 0)))";
  (* the argument has no normal form, but nobody asks for it *)
  let omega = "x" @=> (v "x" $ v "x") in
  check "(λx. λy. x) y Ω" (normal (k $ v "y" $ (omega $ omega))) "0";
  if !failed then exit 1

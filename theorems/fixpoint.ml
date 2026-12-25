(*
  Recursion without let rec.

  A type that can receive itself is enough to write x x,
  and x x is enough for everything else.

    fix f  |->*  f (fix f)

  The same type is a paradox in a logic, see fixpoint.lean.
  Run with: ocaml fixpoint.ml
*)

(* the self is to the left of an arrow, a negative recursive type *)
type 'a self = Roll of ('a self -> 'a)

(* x x *)
let self_apply x =
  let (Roll funct) = x in
  funct x

(* λf. (λx. f (λv. x x v)) (λx. f (λv. x x v)) *)
let fix f =
  let half = Roll (fun x -> f (fun v -> self_apply x v)) in
  self_apply half

let factorial =
  fix (fun self n -> match n with 0 -> 1 | n -> n * self (n - 1))

let ackermann =
  fix (fun self m n ->
      match (m, n) with
      | 0, n -> n + 1
      | m, 0 -> self (m - 1) 1
      | m, n -> self (m - 1) (self m (n - 1)))

(* Ω, it has every type and never returns, do not call this *)
let omega () : 'a = self_apply (Roll self_apply)

(* examples *)

let failed = ref false

let check name received expected =
  let passed = Int.equal received expected in
  if not passed then failed := true;
  Printf.printf "%s  %s  =  %d\n" (if passed then "ok  " else "FAIL") name received

let () =
  check "factorial 10" (factorial 10) 3628800;
  check "ackermann 2 3" (ackermann 2 3) 9;
  if !failed then exit 1

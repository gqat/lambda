(*
  The busy beaver of the λ-calculus.

    BB(n) = the size of the largest normal form of a closed term of size n

  The definition fits in a line, but no program computes it for every n.
  This one tries every term and gives up on the ones that take too long,
  so what it prints is a lower bound. See busy_beaver.md.
  Run with: ocaml busy_beaver.ml
*)

type index = int

type term =
  (* n *)
  | T_var of index
  (* λ. M *)
  | T_lambda of term
  (* M N *)
  | T_apply of term * term

(* the number of bits in the binary λ-calculus of John Tromp *)
let rec size term =
  match term with
  | T_var var -> var + 2
  | T_lambda body -> 2 + size body
  | T_apply (funct, arg) -> 2 + size funct + size arg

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

(* calls k on every term of this size with free variables below depth *)
let rec each_term ~depth size k =
  let var = size - 2 in
  if var >= 0 && var < depth then k (T_var var);
  if size > 2 then
    each_term ~depth:(depth + 1) (size - 2) (fun body -> k (T_lambda body));
  for funct_size = 2 to size - 4 do
    each_term ~depth funct_size (fun funct ->
        each_term ~depth
          (size - 2 - funct_size)
          (fun arg -> k (T_apply (funct, arg))))
  done

let rec shift ~by ~cutoff term =
  match term with
  | T_var var -> (
      match var >= cutoff with true -> T_var (var + by) | false -> T_var var)
  | T_lambda body -> T_lambda (shift ~by ~cutoff:(cutoff + 1) body)
  | T_apply (funct, arg) ->
      T_apply (shift ~by ~cutoff funct, shift ~by ~cutoff arg)

let rec subst from to_ term =
  match term with
  | T_var var -> (
      match Int.compare var from with
      | 0 -> shift ~by:from ~cutoff:0 to_
      | order when order > 0 -> T_var (var - 1)
      | _ -> T_var var)
  | T_lambda body -> T_lambda (subst (from + 1) to_ body)
  | T_apply (funct, arg) -> T_apply (subst from to_ funct, subst from to_ arg)

exception Gave_up

let max_steps = 200
let max_size = 5_000

(* leftmost-outermost, so if there is a normal form only the limits can
   stop us from finding it *)
let normalize term =
  let steps = ref 0 in
  let beta body arg =
    incr steps;
    let term = subst 0 arg body in
    if !steps > max_steps || size term > max_size then raise Gave_up;
    term
  in
  let rec head term =
    match term with
    | T_var _ | T_lambda _ -> term
    | T_apply (funct, arg) -> (
        match head funct with
        | T_lambda body -> head (beta body arg)
        | (T_var _ | T_apply _) as funct -> T_apply (funct, arg))
  in
  let rec normal term =
    match head term with
    | T_var var -> T_var var
    | T_lambda body -> T_lambda (normal body)
    | T_apply (funct, arg) ->
        let funct = normal funct in
        T_apply (funct, normal arg)
  in
  normal term

type result = { best : int; champion : term option; gave_up : int; total : int }

let search n =
  let result = ref { best = 0; champion = None; gave_up = 0; total = 0 } in
  each_term ~depth:0 n (fun term ->
      let { best; gave_up; total; champion = _ } = !result in
      result := { !result with total = total + 1 };
      match size (normalize term) with
      | size when size > best ->
          result := { !result with best = size; champion = Some term }
      | _size -> ()
      | exception Gave_up -> result := { !result with gave_up = gave_up + 1 });
  !result

(* examples *)

(* BB(1), BB(2) ... from https://oeis.org/A333479 *)
let known =
  [ 0; 0; 0; 4; 0; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20 ]
  @ [ 22; 24; 26; 30; 42 ]

let failed = ref false

let () =
  print_endline "       n   terms  gave up   BB(n)   champion";
  List.iteri
    (fun index expected ->
      let n = index + 1 in
      let { best; champion; gave_up; total } = search n in
      let passed = Int.equal best expected in
      if not passed then failed := true;
      let champion = match champion with Some term -> show term | None -> "" in
      Printf.printf "%s  %2d  %6d  %7d  %6d   %s\n%!"
        (if passed then "ok  " else "FAIL")
        n total gave_up best champion)
    known;
  if !failed then exit 1

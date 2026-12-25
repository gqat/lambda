(*
  All the ways to reduce a term, as one graph.

    vertex   a term, up to α
    edge     M → N when some β step turns M into N

  Two redexes that give the same term are one edge.
  This writes graphs.svg. Run with: ocaml graphs.ml
*)

type term =
  (* n *)
  | T_var of int
  (* λ. M *)
  | T_lambda of term
  (* M N *)
  | T_apply of term * term

(* with indices, α-equivalent terms are equal *)

let rec shift by cutoff term =
  match term with
  | T_var var -> T_var (if var < cutoff then var else var + by)
  | T_lambda body -> T_lambda (shift by (cutoff + 1) body)
  | T_apply (funct, arg) ->
      T_apply (shift by cutoff funct, shift by cutoff arg)

(* body[depth := arg], and the λ at depth is gone *)
let rec subst depth arg body =
  match body with
  | T_var var when var = depth -> shift depth 0 arg
  | T_var var -> T_var (if var > depth then var - 1 else var)
  | T_lambda body -> T_lambda (subst (depth + 1) arg body)
  | T_apply (funct, other) ->
      T_apply (subst depth arg funct, subst depth arg other)

(* one result for each redex, so there can be repetitions *)
let rec steps term =
  match term with
  | T_var _ -> []
  | T_lambda body -> List.map (fun body -> T_lambda body) (steps body)
  | T_apply (funct, arg) ->
      let here =
        match funct with
        | T_lambda body -> [ subst 0 arg body ]
        | _ -> []
      in
      let left = List.map (fun funct -> T_apply (funct, arg)) (steps funct) in
      let right = List.map (fun arg -> T_apply (funct, arg)) (steps arg) in
      here @ left @ right

let rec size term =
  match term with
  | T_var _ -> 1
  | T_lambda body -> 1 + size body
  | T_apply (funct, arg) -> 1 + size funct + size arg

(* graphs *)

type graph = {
  (* breadth first, the start is vertex 0 *)
  vertices : term array;
  edges : (int * int) list;
}

exception Too_big

(* only the vertices that pass keep, and at most limit of them *)
let explore ?(keep = fun _ -> true) ?(limit = 1000) start =
  let found = Hashtbl.create 64 and queue = Queue.create () in
  let add term =
    match Hashtbl.find_opt found term with
    | Some id -> id
    | None ->
        let id = Hashtbl.length found in
        if id >= limit then raise Too_big;
        Hashtbl.add found term id;
        Queue.add (id, term) queue;
        id
  in
  ignore (add start);
  let rec loop vertices edges =
    match Queue.take_opt queue with
    | None ->
        {
          vertices = Array.of_list (List.rev vertices);
          edges = List.sort_uniq compare edges;
        }
    | Some (id, term) ->
        let next = List.filter keep (steps term) in
        let out = List.map (fun term -> (id, add term)) next in
        loop (term :: vertices) (out @ edges)
  in
  loop [] []

let count graph = (Array.length graph.vertices, List.length graph.edges)

let normal_forms graph =
  List.filter (fun term -> steps term = []) (Array.to_list graph.vertices)

module Ints = Set.Make (Int)

(* every vertex that can be reached from start, start too *)
let reach graph start =
  let rec visit seen id =
    if Ints.mem id seen then seen
    else
      List.fold_left
        (fun seen (from, into) -> if from = id then visit seen into else seen)
        (Ints.add id seen) graph.edges
  in
  visit Ints.empty start

let joinable graph =
  let reached = Array.init (Array.length graph.vertices) (reach graph) in
  Array.for_all
    (fun left ->
      Array.for_all (fun right -> not (Ints.disjoint left right)) reached)
    reached

(* what the vertices and edges of x M N should be, from those of M and N *)
let is_product both left right =
  let pair m n = T_apply (T_apply (T_var 0, m), n) in
  let all graph = Array.to_list graph.vertices in
  let ends { vertices; _ } (from, into) = (vertices.(from), vertices.(into)) in
  let arrows graph = List.map (ends graph) graph.edges in
  let vertices =
    List.concat_map (fun m -> List.map (pair m) (all right)) (all left)
  in
  let edges =
    List.concat_map
      (fun (m, m') -> List.map (fun n -> (pair m n, pair m' n)) (all right))
      (arrows left)
    @ List.concat_map
        (fun (n, n') -> List.map (fun m -> (pair m n, pair m n')) (all left))
        (arrows right)
  in
  let same a b = List.sort_uniq compare a = List.sort_uniq compare b in
  same (all both) vertices && same (arrows both) edges

(* terms *)

let v var = T_var var
let lam body = T_lambda body
let ( $ ) funct arg = T_apply (funct, arg)
let i = lam (v 0)
let k = lam (lam (v 1))
let omega = lam (v 0 $ v 0)
let big_omega = omega $ omega
let omega3 = lam (v 0 $ v 0 $ v 0)

(* λx. x (I I) ... (I I), with n arguments *)
let cube n =
  let rec apply n = if n = 0 then v 0 else apply (n - 1) $ (i $ i) in
  lam (apply n)

let copy = omega $ (i $ i)
let escape = k $ i $ big_omega
let ray = omega3 $ omega3
let ladder = lam (v 0 $ ray $ (i $ i))

(* all closed terms with n nodes, under depth λ *)
let rec terms depth n =
  if n = 1 then List.init depth v
  else
    List.map lam (terms (depth + 1) (n - 1))
    @ List.concat_map
        (fun m ->
          List.concat_map
            (fun funct ->
              List.map (fun arg -> funct $ arg) (terms depth (n - 1 - m)))
            (terms depth m))
        (List.init (max 0 (n - 2)) succ)

(* svg *)

type panel = {
  name : string;
  graph : graph;
  (* one point for each vertex, in the order of explore *)
  points : (int * int) list;
  (* vertices where the graph goes on *)
  more : int list;
}

(* shorten the edge so the arrow does not go under the dot *)
let arrow (x1, y1) (x2, y2) =
  let dx = x2 -. x1 and dy = y2 -. y1 in
  let length = Float.hypot dx dy in
  let ux = dx /. length and uy = dy /. length in
  let tip_x = x2 -. (9. *. ux) and tip_y = y2 -. (9. *. uy) in
  let wing side =
    Printf.sprintf "%.1f %.1f"
      (tip_x -. (9. *. ux) -. (side *. 4.5 *. uy))
      (tip_y -. (9. *. uy) +. (side *. 4.5 *. ux))
  in
  Printf.sprintf
    "<path class=\"e\" d=\"M%.1f %.1fL%.1f %.1f\"/>\n\
     <path class=\"h\" d=\"M%.1f %.1fL%sL%sZ\"/>\n"
    x1 y1 (tip_x -. (5. *. ux)) (tip_y -. (5. *. uy))
    tip_x tip_y (wing 1.) (wing (-1.))

(* a circle above the dot, the arrow comes back from the right *)
let self (x, y) =
  Printf.sprintf
    "<path class=\"e\" d=\"M%.1f %.1fC%.1f %.1f %.1f %.1f %.1f %.1f\"/>\n\
     <path class=\"h\" d=\"M%.1f %.1fl9.5 -5l-1.5 -4.5l-5.5 -1Z\"/>\n"
    (x -. 5.) (y -. 6.) (x -. 34.) (y -. 48.) (x +. 34.) (y -. 48.) (x +. 9.)
    (y -. 13.) (x +. 4.) (y -. 6.)

let dashed (x, y) =
  Printf.sprintf "<path class=\"m\" d=\"M%.1f %.1fh36\"/>\n" (x +. 11.) y

let show_panel index panel =
  let column = index mod 3 and row = index / 3 in
  let xs = List.map fst panel.points and ys = List.map snd panel.points in
  let low = List.fold_left min max_int and high = List.fold_left max min_int in
  (* center the drawing, three in a row *)
  let left = (300 * column) + 150 - ((low xs + high xs) / 2)
  and top = [| 115; 320 |].(row) - ((low ys + high ys) / 2) in
  let points =
    Array.of_list
      (List.map
         (fun (x, y) -> (float (left + x), float (top + y)))
         panel.points)
  in
  let edge (from, into) =
    if from = into then self points.(from)
    else arrow points.(from) points.(into)
  in
  let dot id term =
    let kind =
      if steps term = [] then "nf" else if id = 0 then "start" else "dot"
    in
    let x, y = points.(id) in
    Printf.sprintf "<circle class=\"%s\" cx=\"%.1f\" cy=\"%.1f\" r=\"6\"/>\n"
      kind x y
  in
  String.concat "" (List.map edge panel.graph.edges)
  ^ String.concat "" (List.map (fun id -> dashed points.(id)) panel.more)
  ^ String.concat ""
      (Array.to_list (Array.mapi dot panel.graph.vertices))
  ^ Printf.sprintf "<text x=\"%d\" y=\"%d\">%s</text>\n"
      ((300 * column) + 150)
      [| 238; 385 |].(row)
      panel.name

let show panels =
  Printf.sprintf
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 900 405\" \
     role=\"img\" aria-label=\"reduction graphs of six λ-terms\">\n\
     <style>\n\
     .e, .m { fill: none; stroke: #59636e; stroke-width: 2; }\n\
     .m { stroke-dasharray: 3 6; }\n\
     .h { fill: #59636e; }\n\
     .dot { fill: #1f2328; }\n\
     .start { fill: #ffffff; stroke: #1f2328; stroke-width: 3; }\n\
     .nf { fill: #1a7f37; }\n\
     text { fill: #59636e; font: italic 18px Georgia, serif; text-anchor: \
     middle; }\n\
     @media (prefers-color-scheme: dark) {\n\
     .e, .m { stroke: #9198a1; }\n\
     .h { fill: #9198a1; }\n\
     .dot { fill: #f0f6fc; }\n\
     .start { fill: #0d1117; stroke: #f0f6fc; }\n\
     .nf { fill: #3fb950; }\n\
     text { fill: #9198a1; }\n\
     }\n\
     </style>\n\
     %s</svg>\n"
    (String.concat "" (List.mapi show_panel panels))

let panels () =
  let whole name term points =
    { name; graph = explore term; points; more = [] }
  in
  let part name term bound points more =
    let keep term = size term <= bound in
    { name; graph = explore ~keep term; points; more }
  in
  [
    whole "λx. x (I I) (I I) (I I)" (cube 3)
      [
        (80, 0); (0, 55); (80, 55); (160, 55);
        (0, 120); (80, 120); (160, 120); (80, 175);
      ];
    whole "(λx. x x) (I I)" copy
      [
        (80, 0); (30, 45); (160, 70); (0, 100); (60, 100); (80, 145); (80, 195);
      ];
    (* four rungs *)
    part "λx. x (ω₃ ω₃) (I I)" ladder (size ladder + 21)
      [
        (0, 0); (60, 0); (0, 70); (120, 0); (60, 70); (180, 0); (120, 70);
        (180, 70);
      ]
      [ 5; 7 ];
    whole "Ω" big_omega [ (0, 0) ];
    whole "K I Ω" escape [ (0, 0); (75, 0); (150, 0) ];
    part "ω₃ ω₃" ray (size ray + 21)
      [ (0, 0); (60, 0); (120, 0); (180, 0) ]
      [ 3 ];
  ]

(* examples *)

let failed = ref false

let check name passed =
  if not passed then failed := true;
  Printf.printf "%s  %s\n" (if passed then "ok  " else "FAIL") name

let () =
  let counts term expected = count (explore term) = expected in
  check "Ω is one vertex with a loop" (counts big_omega (1, 1));
  let twice = i $ (i $ i) in
  check "I (I I) has two redexes and one edge"
    (steps twice = [ i $ i; i $ i ] && counts twice (3, 2));
  check "n redexes side by side, 2ⁿ vertices and n 2ⁿ⁻¹ edges"
    (List.for_all
       (fun n -> counts (cube n) (1 lsl n, n * (1 lsl n) / 2))
       (List.init 8 Fun.id));
  check "a copied redex, 7 vertices and 8 edges" (counts copy (7, 8));
  check "K I Ω, 3 vertices and 4 edges" (counts escape (3, 4));
  let factors = [ i; i $ i; twice; copy; big_omega; escape ] in
  check "x M N is the product of the graphs of M and N"
    (List.for_all
       (fun m ->
         List.for_all
           (fun n ->
             is_product
               (explore (v 0 $ m $ n))
               (explore m) (explore n))
           factors)
       factors);
  (* the two that do not end, the first 50 terms *)
  let rec line n term =
    n = 0
    ||
    match steps term with
    | [ next ] -> size next = size term + 7 && line (n - 1) next
    | _ -> false
  in
  check "ω₃ ω₃ has one redex and grows, 50 steps" (line 50 ray);
  let endless term =
    match explore ~limit:100 term with
    | _ -> false
    | exception Too_big -> true
  in
  check "more than 100 vertices for both" (endless ray && endless ladder);
  let examples =
    [ cube 3; copy; escape; big_omega; twice; v 0 $ twice $ (i $ i) ]
  in
  let closed = List.concat_map (terms 0) (List.init 12 succ) in
  let graphs terms =
    List.filter_map
      (fun term ->
        match explore ~limit:100 term with
        | graph -> Some graph
        | exception Too_big -> None)
      terms
  in
  let small = graphs closed in
  Printf.printf
    "      %d closed terms up to 12 nodes, %d graphs of up to 100 vertices\n"
    (List.length closed) (List.length small);
  let graphs = graphs examples @ small in
  check "at most one normal form"
    (List.for_all (fun g -> List.length (normal_forms g) <= 1) graphs);
  check "any two vertices have a common reduct"
    (List.for_all joinable graphs);
  let panels = panels () in
  check "one point for each vertex"
    (List.for_all
       (fun p -> List.length p.points = Array.length p.graph.vertices)
       panels);
  let path = Filename.concat (Filename.dirname Sys.argv.(0)) "graphs.svg" in
  Out_channel.with_open_bin path (fun file ->
      Out_channel.output_string file (show panels));
  check "graphs.svg" (Sys.file_exists path);
  if !failed then exit 1

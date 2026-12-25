(*
  A λ-term is a drawing.

    λ             a horizontal bar
    a variable    a line that hangs from the bar of its λ
    M N           a link between the leftmost lines of M and N

  No names and no numbers, a variable is connected to its λ.
  The notation is from https://tromp.github.io/cl/diagrams.html
  This writes diagram.svg. Run with: ocaml diagram.ml
*)

type term =
  (* n *)
  | T_var of int
  (* λ. M *)
  | T_lambda of term
  (* M N *)
  | T_apply of term * term

type kind = K_bar | K_line | K_link

(* x₁, y₁, x₂, y₂ in cells *)
type line = { kind : kind; x1 : int; y1 : int; x2 : int; y2 : int }

(* stem is the column of the leftmost line, it ends at bottom,
   next is the first free column *)
type drawing = { stem : int; bottom : int; next : int; lines : line list }

(* bars has the height of each λ around, the closest one first *)
let rec draw bars ~x ~y term =
  match term with
  | T_var var ->
      let bar = List.nth bars var in
      let line = { kind = K_line; x1 = x; y1 = bar; x2 = x; y2 = y } in
      { stem = x; bottom = y; next = x + 1; lines = [ line ] }
  | T_lambda body ->
      let body = draw (y :: bars) ~x ~y:(y + 1) body in
      let bar =
        { kind = K_bar; x1 = x; y1 = y; x2 = body.next - 1; y2 = y }
      in
      { body with lines = bar :: body.lines }
  | T_apply (funct, arg) ->
      let funct = draw bars ~x ~y funct in
      let arg = draw bars ~x:funct.next ~y arg in
      let link = 1 + max funct.bottom arg.bottom in
      let down side =
        {
          kind = K_line;
          x1 = side.stem;
          y1 = side.bottom;
          x2 = side.stem;
          y2 = link;
        }
      in
      let across =
        { kind = K_link; x1 = funct.stem; y1 = link; x2 = arg.stem; y2 = link }
      in
      {
        stem = funct.stem;
        bottom = link;
        next = arg.next;
        lines = (down funct :: down arg :: across :: funct.lines) @ arg.lines;
      }

(* svg *)

let cell = 14
let height = 200
let gap = 56

(* bars are a bit wider, otherwise the one in λ. 0 is a dot,
   links only cover the corners *)
let segment ~left ~top line =
  let wide = match line.kind with K_bar -> 6 | K_link -> 2 | K_line -> 0 in
  Printf.sprintf "M%d %dL%d %d"
    (left + (line.x1 * cell) - wide)
    (top + (line.y1 * cell))
    (left + (line.x2 * cell) + wide)
    (top + (line.y2 * cell))

let show_drawing ~left (name, drawing) =
  let width = (drawing.next - 1) * cell in
  (* every drawing stands on the same floor *)
  let top = height - 60 - (drawing.bottom * cell) in
  let path = String.concat "" (List.map (segment ~left ~top) drawing.lines) in
  let text =
    Printf.sprintf "<text x=\"%d\" y=\"%d\">%s</text>"
      (left + (width / 2))
      (height - 22) name
  in
  (left + width + gap, Printf.sprintf "<path d=\"%s\"/>\n%s\n" path text)

let show drawings =
  let right, body =
    List.fold_left
      (fun (left, body) drawing ->
        let left, text = show_drawing ~left drawing in
        (left, body ^ text))
      (gap, "") drawings
  in
  Printf.sprintf
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 %d %d\" \
     role=\"img\" aria-label=\"λ-terms as diagrams\">\n\
     <style>\n\
     path { fill: none; stroke: #1f2328; stroke-width: 4; }\n\
     text { fill: #59636e; font: italic 18px Georgia, serif; text-anchor: \
     middle; }\n\
     @media (prefers-color-scheme: dark) {\n\
     path { stroke: #f0f6fc; }\n\
     text { fill: #9198a1; }\n\
     }\n\
     </style>\n\
     %s</svg>\n"
    right height body

(* examples *)

let v var = T_var var
let lam body = T_lambda body
let ( $ ) funct arg = T_apply (funct, arg)
let i = lam (v 0)
let k = lam (lam (v 1))
let s = lam (lam (lam (v 2 $ v 0 $ (v 1 $ v 0))))
let omega = lam (v 0 $ v 0)
let two = lam (lam (v 1 $ (v 1 $ v 0)))

let y =
  let half = lam (v 1 $ (v 0 $ v 0)) in
  lam (half $ half)

(* 2 2 2 2 = 65536 *)
let tower = two $ two $ two $ two
let failed = ref false

let check name passed =
  if not passed then failed := true;
  Printf.printf "%s  %s\n" (if passed then "ok  " else "FAIL") name

let rec count term =
  match term with
  | T_var _ -> 1
  | T_lambda body -> count body
  | T_apply (funct, arg) -> count funct + count arg

let () =
  let drawing = draw [] ~x:0 ~y:0 in
  let bar = { kind = K_bar; x1 = 0; y1 = 0; x2 = 0; y2 = 0 } in
  check "λ. 0 is a bar and a line"
    ((drawing i).lines = [ bar; { bar with kind = K_line; y2 = 1 } ]);
  let one_column_each term = Int.equal (drawing term).next (count term) in
  check "one column for each variable"
    (List.for_all one_column_each [ i; k; s; omega; two; y; tower ]);
  let named =
    [ ("I", i); ("K", k); ("S", s); ("2", two); ("ω", omega) ]
    @ [ ("Y", y); ("Ω", omega $ omega); ("2 2 2 2", tower) ]
  in
  let text = show (List.map (fun (name, term) -> (name, drawing term)) named) in
  let path = Filename.concat (Filename.dirname Sys.argv.(0)) "diagram.svg" in
  Out_channel.with_open_bin path (fun file ->
      Out_channel.output_string file text);
  check "diagram.svg" (Sys.file_exists path);
  if !failed then exit 1

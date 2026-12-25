<div align="center">

# λ

![I, K, S, 2, ω, Y, Ω and 2 2 2 2 as diagrams](terms/diagram.svg)

</div>

λ-calculus and type theory. One idea per file, in OCaml, Lean or Haskell, the note is next to the code.

To start somewhere: [capture](terms/capture.md), [de Bruijn](terms/debruijn.md), [evaluation](terms/nbe.md), [simple types](types/stlc.md), and then [why typed programs halt](theorems/halts.md).

**[terms](terms)**
[capture](terms/capture.md) ·
[de Bruijn](terms/debruijn.md) ·
[diagrams](terms/diagram.md) ·
[evaluation](terms/nbe.md) ·
[busy beaver](terms/busy_beaver.md) ·
[reduction graphs](terms/graphs.md)

**[types](types)**
[simple](types/stlc.md) ·
[typed terms](types/typed.md) ·
[Hindley–Milner](types/hindley_milner.md) ·
[System F](types/system_f.md) ·
[multi types](types/multi.md) ·
[dependent](types/dependent.md) ·
[pure type systems](types/pts.md) ·
[Church encodings](types/church.md) ·
[continuity](types/dialogue.md) ·
[seven trees in one](types/seven_trees.md)

**[theorems](theorems)**
[Church–Rosser](theorems/confluence.md) ·
[typed programs halt](theorems/halts.md) ·
[fixpoints and Curry's paradox](theorems/fixpoint.md) ·
[Lawvere](theorems/lawvere.md) ·
[Scott](theorems/scott.md) ·
[Böhm](theorems/bohm.md) ·
[two birds](theorems/mockingbird.md) ·
[parallel or](theorems/parallel_or.md)

**[conjectures](conjectures.md)**, some with a claimed answer.

**[proofs](proofs/erdos-811)**, Erdős 811 for K₅ and K₆, in Lean with Mathlib.

[![Six reduction graphs: a cube, a copied redex, an infinite ladder, two graphs with loops, and a ray](terms/graphs.svg)](terms/graphs.md)

```sh
sh check.sh        # runs the examples, checks the proofs
```

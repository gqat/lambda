<div align="center">

# λ

![I, K, S, 2, ω, Y, Ω and 2 2 2 2 as λ-diagrams](diagram.svg)

*λ-calculus and type theory, in OCaml, Lean and prose*

</div>

```text
(λx. λy. x) y   ⟶   λy′. y
```

One idea per file. The notes have the mathematics, the OCaml runs it, and Lean checks the proofs.

## Terms

| idea | | |
|---|---|---|
| **Capture**, when a name means two things | [note](capture.md) | [OCaml](capture.ml) |
| **de Bruijn**, no names at all | [note](debruijn.md) | [OCaml](debruijn.ml) |
| **Diagrams**, a term is a drawing | [note](diagram.md) | [OCaml](diagram.ml) |
| **Normalization by evaluation**, run it and read it back | [note](nbe.md) | [OCaml](nbe.ml) |
| **Busy beaver**, how much a term of size `n` can say | [note](busy_beaver.md) | [OCaml](busy_beaver.ml) |

## Types

| idea | | |
|---|---|---|
| **Simple types**, `Γ ⊢ M ⇒ A` and `Γ ⊢ M ⇐ A` | [note](stlc.md) | [OCaml](stlc.ml) |
| **System F**, `∀α. α → α` applied to itself | [note](system_f.md) | [OCaml](system_f.ml) |
| **Dependent types**, `refl : 2 + 2 ≡ 4` | [note](dependent.md) | [OCaml](dependent.ml) |
| **Pure type systems**, all of them at once | [note](pts.md) | [Lean](pts.lean) |

## Theorems

| theorem | | |
|---|---|---|
| `∅ ⊢ M : A` implies `∅ ⊢ M ⇓ v` | [note](halts.md) | [Lean](halts.lean) |
| `S ≅ (S → α)` implies `α` | [note](fixpoint.md) | [Lean](fixpoint.lean), [OCaml](fixpoint.ml) |
| `e : A ↠ (A → B)` implies `∀ f : B → B. ∃ b. f b = b` | [note](lawvere.md) | [Lean](lawvere.lean) |
| `⌜m⌝ + ⌜n⌝ = ⌜m + n⌝`, and what `Prop` can do that `Type` cannot | [note](church.md) | [Lean](church.lean) |
| `∀ x. ∃ y. x y = y`, with two birds | [note](mockingbird.md) | [Lean](mockingbird.lean) |

## Conjectures

```math
\forall P \in \mathrm{PTS}.\quad P \models \mathrm{WN} \implies P \models \mathrm{SN}
```

Barendregt, Geuvers and Klop asked in the nineties, and an answer showed up in 2026. This one and a few more are in [conjectures.md](conjectures.md), with what is known about each.

## Running

There are no dependencies.

```sh
ocaml nbe.ml        # OCaml 5
lean halts.lean     # Lean 4, the version is in lean-toolchain
sh check.sh         # everything
```

The OCaml files check their own examples. The Lean files have no `sorry`, and print the axioms that each theorem uses.

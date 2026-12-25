# Erdős 811 for K₅ and K₆

Colour the edges of K_n with m colours so that every vertex sees each colour the same number of times. Erdős asked which graphs G, with m = e(G), must then show up rainbow, every edge a different colour, for all large n ≡ 1 (mod m). Axenovich and Clemen conjectured that no K_q with q ≥ 4 does.

This folder proves it in Lean for q = 5 and q = 6:

```lean
theorem Rainbow811.K5.not_rainbow : ¬ Erdos811.HasRainbowProperty (⊤ : SimpleGraph (Fin 5))
theorem Rainbow811.K6.not_rainbow : ¬ Erdos811.HasRainbowProperty (⊤ : SimpleGraph (Fin 6))
```

The definitions are copied verbatim from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/811.lean), where these are instances of `erdos_811.variants.cliques_conjecture`.

## How

- A balanced 10-colouring of K₂₁ with no rainbow K₅, and a balanced 15-colouring of K₁₆ with no rainbow K₆, found by computer.
- The kernel checks them with `decide +kernel`: a backtracking search that stops as soon as a colour repeats, proved sound once in `Gen.lean`. There is no `native_decide`.
- A base colouring of K_B lifts to K_B × K_V, using the base colour between blocks and the old colour inside a block. Any q vertices are then all in one block, all in different blocks, or two share a block and a third does not, and in that last case two edges get the same colour. So there are counterexamples on B^k vertices for every k.

## Not new

Kitamura ([erdos-811-lean](https://github.com/KitaKen1/erdos-811-lean), September 2026) and the Ansatz report ([arXiv:2610.02945](https://arxiv.org/abs/2610.02945)) already settle every q ≥ 4, with the same base sizes. K₄ is Clemen and Wagner, formalized in [lean-aportes](https://github.com/GurdjieffTrader/lean-aportes), whose lift is the one generalised here. This is an independent re-derivation, kept as an exercise.

## Build

Mathlib, so it lives apart from `check.sh`:

```sh
lake exe cache get
lake build
```

The search modules take a few minutes each. `Gen.lean` and the files adapted from formal-conjectures are Apache 2.0, see [LICENSE-APACHE](LICENSE-APACHE).

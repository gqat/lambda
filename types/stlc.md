# Simple types

A λ does not say the type of its argument. This checker does not guess, so somebody else has to say it. Either the type comes out of the term, or it goes in. The code is in [stlc.ml](stlc.ml).

## Syntax

```math
A, B \;::=\; \mathbb{B} \;\mid\; A \to B
```

```math
M, N, L \;::=\; x \;\mid\; \lambda x.\, M \;\mid\; M\; N \;\mid\; (M : A) \;\mid\; \mathrm{true} \;\mid\; \mathrm{false} \;\mid\; \mathrm{if}\; M\; \mathrm{then}\; N\; \mathrm{else}\; L
```

```math
\Gamma \;::=\; \cdot \;\mid\; \Gamma, x : A
```

## Reduction

```math
\frac{}{(\lambda x.\, M)\; N \;\longrightarrow\; M[x := N]}\;\beta
\qquad
\frac{}{(M : A) \;\longrightarrow\; M}\;\mathrm{Ann}
```

```math
\frac{}{\mathrm{if}\; \mathrm{true}\; \mathrm{then}\; N\; \mathrm{else}\; L \;\longrightarrow\; N}\;\mathrm{IfTrue}
\qquad
\frac{}{\mathrm{if}\; \mathrm{false}\; \mathrm{then}\; N\; \mathrm{else}\; L \;\longrightarrow\; L}\;\mathrm{IfFalse}
```

## Typing

```text
Γ ⊢ M ⇒ A     the type comes out
Γ ⊢ M ⇐ A     the type goes in
```

```math
\frac{x : A \in \Gamma}{\Gamma \vdash x \Rightarrow A}\;\mathrm{Var}
\qquad
\frac{}{\Gamma \vdash \mathrm{true} \Rightarrow \mathbb{B}}\;\mathrm{True}
\qquad
\frac{}{\Gamma \vdash \mathrm{false} \Rightarrow \mathbb{B}}\;\mathrm{False}
```

```math
\frac{\Gamma \vdash M \Leftarrow A}{\Gamma \vdash (M : A) \Rightarrow A}\;\mathrm{Ann}
\qquad
\frac{\Gamma \vdash M \Rightarrow A \to B \qquad \Gamma \vdash N \Leftarrow A}{\Gamma \vdash M\; N \Rightarrow B}\;\mathrm{App}
```

```math
\frac{\Gamma \vdash M \Leftarrow \mathbb{B} \qquad \Gamma \vdash N \Rightarrow A \qquad \Gamma \vdash L \Leftarrow A}{\Gamma \vdash \mathrm{if}\; M\; \mathrm{then}\; N\; \mathrm{else}\; L \Rightarrow A}\;\mathrm{If}\Rightarrow
```

```math
\frac{\Gamma, x : A \vdash M \Leftarrow B}{\Gamma \vdash \lambda x.\, M \Leftarrow A \to B}\;\mathrm{Lam}
\qquad
\frac{\Gamma \vdash M \Leftarrow \mathbb{B} \qquad \Gamma \vdash N \Leftarrow A \qquad \Gamma \vdash L \Leftarrow A}{\Gamma \vdash \mathrm{if}\; M\; \mathrm{then}\; N\; \mathrm{else}\; L \Leftarrow A}\;\mathrm{If}\Leftarrow
```

```math
\frac{\Gamma \vdash M \Rightarrow A \qquad A = B}{\Gamma \vdash M \Leftarrow B}\;\mathrm{Sub}
```

## Who knows the type

```text
(λx. x) true               rejected, nobody said the type of x
((λx. x) : 𝔹 → 𝔹) true    accepted, the annotation knows
twice (λx. not x) true     accepted, twice : (𝔹 → 𝔹) → 𝔹 → 𝔹 knows
```

Here `not` is `λx. if x then false else true` with its annotation.

No annotation saves `λx. x x`. If `x : A`, then `A = A → B`, and no finite type is inside of itself.

What the types buy is in [halts.md](../theorems/halts.md).

## References

- B. C. Pierce, D. N. Turner, *Local type inference*, 2000.
- J. Dunfield, N. Krishnaswami, *Bidirectional typing*, 2021.

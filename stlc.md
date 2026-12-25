# Simply Typed λ-Calculus

Simple types rule out terms like `true false` and `λx. x x` before running them. Bidirectional checking splits typing into synthesis and checking so lambdas do not need parameter annotations when their type is already known from the surrounding context (Pierce and Turner, *Local Type Inference*, ACM TOPLAS, 2000; Dunfield and Krishnaswami, *Bidirectional Typing*, ACM Computing Surveys, 2021). The code is in [stlc.ml](stlc.ml).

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

Arrow types associate to the right: `A → B → C` means `A → (B → C)`.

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

Every well-typed term in the simply typed λ-calculus is strongly normalizing (Tait, *Intensional Interpretations of Functionals of Finite Type I*, Journal of Symbolic Logic, 1967).

## Typing

There are two judgments:

```text
Γ ⊢ M ⇒ A     infer (synthesize) the type A of M
Γ ⊢ M ⇐ A     check M against the known type A
```

Inference rules:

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

Checking rules:

```math
\frac{\Gamma, x : A \vdash M \Leftarrow B}{\Gamma \vdash \lambda x.\, M \Leftarrow A \to B}\;\mathrm{Lam}
\qquad
\frac{\Gamma \vdash M \Leftarrow \mathbb{B} \qquad \Gamma \vdash N \Leftarrow A \qquad \Gamma \vdash L \Leftarrow A}{\Gamma \vdash \mathrm{if}\; M\; \mathrm{then}\; N\; \mathrm{else}\; L \Leftarrow A}\;\mathrm{If}\Leftarrow
```

```math
\frac{\Gamma \vdash M \Rightarrow A \qquad A = B}{\Gamma \vdash M \Leftarrow B}\;\mathrm{Sub}
```

## Where annotations are needed

Below, `not` is `λx. if x then false else true` with its annotation. Lambdas have no `⇒` rule. They only work in checking positions, such as inside `(M : A)`, as the argument of an application, or in the branches of a checked `if`.

```text
(λx. x) true               rejected: the head of an application must be inferred
((λx. x) : 𝔹 → 𝔹) true    accepted: ⇒ 𝔹
twice (λx. not x) true     accepted: twice has type (𝔹 → 𝔹) → 𝔹 → 𝔹, so its argument is checked
```

Even with an annotation, `λx. x x` has no simple type. If `x : A`, then `x x` requires `A` to be an arrow type `A → B`, so `A = A → B`. That is impossible for finite types, because `A → B` strictly contains `A`.

# System F

System F adds type variables and universal quantification `∀α. A` to the simply typed λ-calculus (Girard, *Interprétation fonctionnelle et élimination des coupures de l'arithmétique d'ordre supérieur*, 1972; Reynolds, *Towards a Theory of Type Structure*, 1974). Booleans and natural numbers do not need to be built in; their Church encodings are typable directly. The code is in [system_f.ml](system_f.ml).

## Syntax

```math
A, B \;::=\; \alpha \;\mid\; A \to B \;\mid\; \forall \alpha.\, A
```

```math
M, N \;::=\; x \;\mid\; \lambda x : A.\, M \;\mid\; M\; N \;\mid\; \Lambda \alpha.\, M \;\mid\; M\; [A]
```

```math
\Delta \;::=\; \cdot \;\mid\; \Delta, \alpha
\qquad
\Gamma \;::=\; \cdot \;\mid\; \Gamma, x : A
```

Type arguments and lambdas are written explicitly (Church-style). For the Curry-style version without annotations, typability and type checking are both undecidable (Wells, *Typability and Type Checking in System F are Equivalent and Undecidable*, Annals of Pure and Applied Logic, 1999).

## Reduction

```math
\frac{}{(\lambda x : A.\, M)\; N \;\longrightarrow\; M[x := N]}\;\beta
\qquad
\frac{}{(\Lambda \alpha.\, M)\; [A] \;\longrightarrow\; M[\alpha := A]}\;\beta_{\forall}
```

System F is strongly normalizing (Girard, 1972). Type abstractions and type applications have no computational effect, so erasing them yields an ordinary untyped λ-term that computes the same result.

## Typing

Well-formed types check that every free type variable is in `Δ`:

```math
\frac{\alpha \in \Delta}{\Delta \vdash \alpha}
\qquad
\frac{\Delta \vdash A \qquad \Delta \vdash B}{\Delta \vdash A \to B}
\qquad
\frac{\Delta, \alpha \vdash A \qquad \alpha \notin \Delta}{\Delta \vdash \forall \alpha.\, A}
```

Term typing:

```math
\frac{x : A \in \Gamma}{\Delta; \Gamma \vdash x : A}\;\mathrm{Var}
\qquad
\frac{\Delta \vdash A \qquad \Delta; \Gamma, x : A \vdash M : B}{\Delta; \Gamma \vdash \lambda x : A.\, M : A \to B}\;\mathrm{Lam}
```

```math
\frac{\Delta; \Gamma \vdash M : A \to B \qquad \Delta; \Gamma \vdash N : A}{\Delta; \Gamma \vdash M\; N : B}\;\mathrm{App}
```

```math
\frac{\Delta, \alpha; \Gamma \vdash M : A \qquad \alpha \notin \Delta}{\Delta; \Gamma \vdash \Lambda \alpha.\, M : \forall \alpha.\, A}\;\mathrm{TLam}
\qquad
\frac{\Delta; \Gamma \vdash M : \forall \alpha.\, A \qquad \Delta \vdash B}{\Delta; \Gamma \vdash M\; [B] : A[\alpha := B]}\;\mathrm{TApp}
```

The condition `α ∉ Δ` also keeps `α` out of `Γ`, since the types in `Γ` only use variables from `Δ`. It can always be satisfied by renaming.

## Impredicativity

In `TApp`, the argument `B` can be any well-formed type, including one that contains `∀`. For example, `id = Λα. λx : α. x` has type `∀α. α → α` and can be instantiated at its own type:

```text
id [∀α. α → α]     :  (∀α. α → α) → ∀α. α → α
id [∀α. α → α] id  :  ∀α. α → α
```

Church encodings use this whenever a boolean or natural returns another polymorphic value, such as `and = λa. λb. a [Bool] b false`.

## De Bruijn type variables and context shifting

In [system_f.ml](system_f.ml), type variables are de Bruijn indices where `0` is the closest `∀` or `Λ`, and `Δ` is just a count of enclosing `Λ` binders. Two `∀`-types are α-equivalent precisely when they are structurally equal (`=`).

Entering `Λ` adds a new binder at index `0`, so every type already in `Γ` must be shifted up by `1` (`↑¹ Γ`). Without that shift, a variable bound outside `Λ` is captured by the inner `Λ`:

```text
term:     Λα. λx : α. Λβ. (λy : β. y) x
indices:  Λ.  λx : 0. Λ.  (λy : 0. y) x

with ↑¹ Γ:     x has type 1, y expects 0  ⟶  rejected
without ↑¹ Γ:  x stays at 0, y expects 0  ⟶  wrongly accepted as ∀α. α → ∀β. β
```

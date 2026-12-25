# System F

A type can be an argument. That is all that was added, and booleans and numbers come for free. The code is in [system_f.ml](system_f.ml).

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

The types are written in the term, and it is not laziness. Without them, type checking is undecidable, Wells showed it.

## Reduction

```math
\frac{}{(\lambda x : A.\, M)\; N \;\longrightarrow\; M[x := N]}\;\beta
\qquad
\frac{}{(\Lambda \alpha.\, M)\; [A] \;\longrightarrow\; M[\alpha := A]}\;\beta_{\forall}
```

Types do nothing at runtime. Erase them and what is left is an untyped λ-term, the file does it and runs the result with [nbe](../terms/nbe.md). Every reduction ends, this is a theorem of Girard.

## Typing

```math
\frac{\alpha \in \Delta}{\Delta \vdash \alpha}
\qquad
\frac{\Delta \vdash A \qquad \Delta \vdash B}{\Delta \vdash A \to B}
\qquad
\frac{\Delta, \alpha \vdash A \qquad \alpha \notin \Delta}{\Delta \vdash \forall \alpha.\, A}
```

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

## id id

`∀α` is about all types, and that includes the type with the `∀α`.

```text
id                 :  ∀α. α → α
id [∀α. α → α]     :  (∀α. α → α) → ∀α. α → α
id [∀α. α → α] id  :  ∀α. α → α
```

This is impredicativity. It looks like the beginning of a paradox and it is not one.

## The shift that is easy to forget

In the file type variables are de Bruijn indices, so equal types are just `=`. Then going under a `Λ` moves every type in `Γ` one step away.

```text
Λα. λx : α. Λβ. (λy : β. y) x
Λ.  λx : 0. Λ.  (λy : 0. y) x

with the shift     x : 1, but y wants 0     rejected
without it         x : 0, and y wants 0     accepted, α became β
```

It is [capture](../terms/capture.md) again, now in the types.

## References

- J.-Y. Girard, *Interprétation fonctionnelle et élimination des coupures de l'arithmétique d'ordre supérieur*, 1972.
- J. C. Reynolds, *Towards a theory of type structure*, 1974.
- J. B. Wells, *Typability and type checking in System F are equivalent and undecidable*, 1999.

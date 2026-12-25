# Hindley–Milner

The checker for [simple types](stlc.md) asks for annotations, the one for [System F](system_f.md) asks for even more. In between there is a system with some polymorphism and no annotations, ever. The code is in [hindley_milner.hs](hindley_milner.hs).

## Syntax

```text
Type     A, B ::= α | 𝔹 | A → B
Scheme   σ    ::= ∀α₁ … αₙ. A
Term     M, N ::= x | λx. M | M N | let x = M in N | true | false | if M then N else L
```

The `∀` is only at the outside, never inside of an arrow. That is the trade.

## let is not a λ

```math
\frac{\Gamma, x : A \vdash M : B}{\Gamma \vdash \lambda x.\, M : A \to B}
\qquad
\frac{\Gamma \vdash M : A \quad \Gamma, x : \mathrm{gen}(\Gamma, A) \vdash N : B}{\Gamma \vdash \mathsf{let}\; x = M\; \mathsf{in}\; N : B}
```

```math
\frac{x : \forall \bar{\alpha}.\, A \in \Gamma}{\Gamma \vdash x : A[\bar{\alpha} := \bar{B}]}
\qquad
\frac{\Gamma \vdash M : A \to B \quad \Gamma \vdash N : A}{\Gamma \vdash M\; N : B}
```

```math
\frac{}{\Gamma \vdash \mathsf{true}, \mathsf{false} : \mathbb{B}}
\qquad
\frac{\Gamma \vdash M : \mathbb{B} \quad \Gamma \vdash N : A \quad \Gamma \vdash L : A}{\Gamma \vdash \mathsf{if}\; M\; \mathsf{then}\; N\; \mathsf{else}\; L : A}
```

`let x = M in N` and `(λx. N) M` reduce to the same thing, and sometimes only the first one has a type.

```text
let id = λx. x in id id      a → a
(λid. id id) (λx. x)         rejected
```

`let` has already seen the definition, so each `id` gets its own copy of the type. The λ has to work with whatever comes, so there is one type for all of them.

## Solving

Everything unknown is a variable, and each application is an equation.

```text
M : A,  N : B      ⟹   A = B → β      β fresh
```

`λx. x x` asks for `α = α → β`. No finite type is inside of itself, and the occurs check is what notices.

## What must not be generalized

```math
\mathrm{gen}(\Gamma, A) = \forall \bar{\alpha}.\, A \qquad \bar{\alpha} = \mathrm{fv}(A) \setminus \mathrm{fv}(\Gamma)
```

In `λx. let y = x in y` the type of `y` is `α`, but `α` belongs to `x`. Forget the `Γ` and `y : ∀α. α`, then the whole thing is `a → b`, a function that turns anything into anything.

## References

- J. R. Hindley, *The principal type-scheme of an object in combinatory logic*, 1969.
- R. Milner, *A theory of type polymorphism in programming*, 1978.
- L. Damas, R. Milner, *Principal type-schemes for functional programs*, 1982.

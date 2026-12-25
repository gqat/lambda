# Dependent types

When a type can mention a program, checking a type means running it. The code is in [dependent.ml](dependent.ml).

```text
refl Nat 4 : Eq Nat (add 2 2) 4      // accepted
refl Nat 5 : Eq Nat (add 2 2) 5      // rejected
```

## Syntax

```text
M, N, A, B ::= Type | x | (x : A) → B | λx. M | M N | x : A = M; N | (M : A)
```

Terms and types are the same thing. The context has declarations `x : A` and definitions `x : A = M`.

## Typing

`⇒` infers a type, `⇐` checks against one.

```math
\frac{}{\Gamma \vdash \mathsf{Type} \Rightarrow \mathsf{Type}}
\qquad
\frac{x : A \in \Gamma}{\Gamma \vdash x \Rightarrow A}
\qquad
\frac{\Gamma \vdash A \Leftarrow \mathsf{Type} \quad \Gamma \vdash M \Leftarrow A}{\Gamma \vdash (M : A) \Rightarrow A}
```

```math
\frac{\Gamma \vdash A \Leftarrow \mathsf{Type} \quad \Gamma, x : A \vdash B \Leftarrow \mathsf{Type}}{\Gamma \vdash (x : A) \to B \Rightarrow \mathsf{Type}}
\qquad
\frac{\Gamma, x : A \vdash M \Leftarrow B}{\Gamma \vdash \lambda x.\, M \Leftarrow (x : A) \to B}
```

```math
\frac{\Gamma \vdash M \Rightarrow (x : A) \to B \quad \Gamma \vdash N \Leftarrow A}{\Gamma \vdash M\; N \Rightarrow B[x := N]}
\qquad
\frac{\Gamma \vdash M \Rightarrow A \quad A \equiv B}{\Gamma \vdash M \Leftarrow B}
```

```math
\frac{\Gamma \vdash A \Leftarrow \mathsf{Type} \quad \Gamma \vdash M \Leftarrow A \quad \Gamma, x : A = M \vdash N \Rightarrow B}{\Gamma \vdash (x : A = M;\, N) \Rightarrow B[x := M]}
```

A `let` can also be checked, with `⇐` in the last premise and in the conclusion. Its body knows the value of `x`, not only the type, and that is how `add 2 2` gets to compute.

The rule with `A ≡ B` is where the evaluator from [nbe.md](../terms/nbe.md) comes in, run both and compare. Here the comparison also has η, `M ≡ λx. M x`, and `0 + n = n` needs it.

## Equality from nothing

There is no equality in the syntax. It is defined, following Leibniz, two things are equal when everything true about one is true about the other.

```text
Eq    =  λA x y. (P : A → Type) → P x → P y
refl  =  λA x P p. p
```

## Type : Type

It is one rule instead of a tower of universes, and it is inconsistent. Girard showed it in 1972, and Hurkens has a shorter version. So a well-typed term here is a program with a very precise type, not a proof, and the checker itself may loop.

What to do instead of a tower is a good question.

## References

- J.-Y. Girard, *Interprétation fonctionnelle et élimination des coupures de l'arithmétique d'ordre supérieur*, 1972.
- A. J. C. Hurkens, *A simplification of Girard's paradox*, 1995.
- T. Coquand, *An algorithm for type-checking dependent types*, 1996.

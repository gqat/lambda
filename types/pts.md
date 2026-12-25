# Pure type systems

Many type systems, one set of rules. The definitions are in [pts.lean](pts.lean).

```math
\mathcal{S} \text{ sorts} \qquad \mathcal{A} \subseteq \mathcal{S}^2 \text{ axioms} \qquad \mathcal{R} \subseteq \mathcal{S}^3 \text{ rules}
```

```text
M, N, A, B ::= s | x | Π x : A. B | λ x : A. M | M N
```

## Typing

```math
\frac{(s_1, s_2) \in \mathcal{A}}{\varnothing \vdash s_1 : s_2}
\qquad
\frac{\Gamma \vdash A : s \quad x \notin \Gamma}{\Gamma, x : A \vdash x : A}
\qquad
\frac{\Gamma \vdash M : B \quad \Gamma \vdash A : s \quad x \notin \Gamma}{\Gamma, x : A \vdash M : B}
```

```math
\frac{\Gamma \vdash A : s_1 \quad \Gamma, x : A \vdash B : s_2 \quad (s_1, s_2, s_3) \in \mathcal{R}}{\Gamma \vdash \Pi x : A.\, B : s_3}
```

```math
\frac{\Gamma, x : A \vdash M : B \quad \Gamma \vdash \Pi x : A.\, B : s}{\Gamma \vdash \lambda x : A.\, M : \Pi x : A.\, B}
\qquad
\frac{\Gamma \vdash M : \Pi x : A.\, B \quad \Gamma \vdash N : A}{\Gamma \vdash M\; N : B[x := N]}
```

```math
\frac{\Gamma \vdash M : A \quad \Gamma \vdash B : s \quad A \equiv_\beta B}{\Gamma \vdash M : B}
```

## The cube

Two sorts, `∗ : □`, and a choice of which pairs can make a Π.

```text
(∗, ∗)   terms depend on terms    always there
(□, ∗)   terms depend on types    λ2, System F
(□, □)   types depend on types    λω
(∗, □)   types depend on terms    λP

all of them                       λC, the calculus of constructions
```

Three switches, eight systems. With one sort and `∗ : ∗` it is `λ∗`, where Girard's paradox lives.

## Two ways to stop

```math
\begin{aligned}
\mathrm{WN}(M) &= \text{some reduction from } M \text{ ends} \\
\mathrm{SN}(M) &= \text{every reduction from } M \text{ ends}
\end{aligned}
```

`SN → WN` is proved in the file. For untyped terms the converse is false, `(λx. λy. x) z Ω` can stop at `z` or go on forever. For all pure type systems, `WN → SN` is the Barendregt–Geuvers–Klop conjecture. `pts.lean` has the statement, and [conjectures.md](../conjectures.md) what is known about it.

```lean
def BarendregtGeuversKlop : Prop := ∀ P : Spec, P.WN → P.SN
```

## References

- H. P. Barendregt, *Lambda calculi with types*, 1992.
- H. Geuvers, *Logics and type systems*, 1993.

# Capture

Names look harmless, until a substitution moves one under a binder with the same name. The code is in [capture.ml](capture.ml).

## Syntax

```math
M, N, L \;::=\; x \;\mid\; \lambda x.\, M \;\mid\; M\; N
```

## Free variables

```math
\begin{aligned}
\mathrm{FV}(x) &= \{x\} \\
\mathrm{FV}(\lambda x.\, M) &= \mathrm{FV}(M) \setminus \{x\} \\
\mathrm{FV}(M\; N) &= \mathrm{FV}(M) \cup \mathrm{FV}(N)
\end{aligned}
```

## Reduction

```math
\frac{}{(\lambda x.\, M)\; N \;\longrightarrow\; M[x := N]}\;\beta
\qquad
\frac{M \longrightarrow M'}{\lambda x.\, M \longrightarrow \lambda x.\, M'}\;\xi
```

```math
\frac{M \longrightarrow M'}{M\; N \longrightarrow M'\; N}\;\mu
\qquad
\frac{N \longrightarrow N'}{M\; N \longrightarrow M\; N'}\;\nu
```

The code always picks the leftmost-outermost redex.

## Substitution

```text
x[x ≔ N]        ≡  N
y[x ≔ N]        ≡  y                      (y ≠ x)
(M L)[x ≔ N]    ≡  M[x ≔ N] L[x ≔ N]

(λx. M)[x ≔ N]  ≡  λx. M                                               // shadow
(λy. M)[x ≔ N]  ≡  λy. M[x ≔ N]           (y ≠ x, y ∉ FV(N))           // under
(λy. M)[x ≔ N]  ≡  λz. M[y ≔ z][x ≔ N]    (y ≠ x, y ∈ FV(N), z fresh)  // rename

z fresh  ⟺  z ∉ FV(M) ∪ FV(N) ∪ {x}
```

The naive version has no **rename**, it uses **under** without checking `y ∉ FV(N)`.

## What goes wrong

```text
naive   (λx. λy. x) y z  ⟶  (λy. y) z   ⟶  z
right   (λx. λy. x) y z  ⟶  (λy′. y) z  ⟶  y
```

`λx. λy. x` returns its first argument. With the naive version it returned the second one, only because of how a variable was called.

The name of a bound variable should not matter, `λy. y ≡α λz. z`. So maybe the bound variable should not have a name at all, which is the idea behind de Bruijn indices.

## References

- J. Alama, J. Korbmacher, [*The Lambda Calculus*](https://plato.stanford.edu/entries/lambda-calculus/), Stanford Encyclopedia of Philosophy, with the same problem in section 2.

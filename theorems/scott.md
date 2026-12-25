# Scott's theorem

No λ-term can decide anything interesting about λ-terms. This one is on paper only.

**Theorem.** Let `A` be a set of closed terms such that, for `N` closed, `M ∈ A` and `M ≡β N` imply `N ∈ A`. If `A` is decidable, then it is empty or it has every closed term.

## Terms that read terms

A term cannot look inside of another term, `F M` only gets what `M` does. But terms can be numbered, so let `⌜M⌝` be the Church numeral of the number of `M`. Computable functions on numbers are λ-definable, so there are closed terms with

```math
\mathsf{app}\; \ulcorner M \urcorner\; \ulcorner N \urcorner \equiv_\beta \ulcorner M\; N \urcorner
\qquad
\mathsf{num}\; \ulcorner M \urcorner \equiv_\beta \ulcorner \ulcorner M \urcorner \urcorner
```

## Terms that read themselves

**Lemma.** For every closed `F` there is a closed `X` with `F ⌜X⌝ ≡β X`.

Take `W = λx. F (app x (num x))` and `X = W ⌜W⌝`.

```math
\begin{aligned}
X &= W\; \ulcorner W \urcorner \\
  &\equiv_\beta F\; (\mathsf{app}\; \ulcorner W \urcorner\; (\mathsf{num}\; \ulcorner W \urcorner)) \\
  &\equiv_\beta F\; (\mathsf{app}\; \ulcorner W \urcorner\; \ulcorner \ulcorner W \urcorner \urcorner) \\
  &\equiv_\beta F\; \ulcorner W\; \ulcorner W \urcorner \urcorner \\
  &= F\; \ulcorner X \urcorner \qquad \blacksquare
\end{aligned}
```

It is `Y` again, but `x x` became `x ⌜x⌝`.

## The proof

Suppose that `A` is decidable, with some `a ∈ A` and some closed `b ∉ A`. Then there is a closed `D` that decides it.

```math
D\; \ulcorner M \urcorner \equiv_\beta
\begin{cases}
\lambda x.\, \lambda y.\, x & M \in A \\
\lambda x.\, \lambda y.\, y & M \notin A
\end{cases}
```

Use the lemma with `F = λx. D x b a`, a term that asks what it is and then does the opposite.

```text
X  ≡β  D ⌜X⌝ b a

X ∈ A    ⟹   X ≡β b   ⟹   X ∉ A
X ∉ A    ⟹   X ≡β a   ⟹   X ∈ A
```

Both are impossible. ∎

## What is lost

```text
{ M closed | M has a normal form }     not decidable
{ M closed | M ≡β λx. x }              not decidable, so neither is ≡β
{ M closed | M ≡β Ω }                  not decidable either
```

Each one is closed under `≡β`, has something in it, and misses something. The type checker in [dependent.md](../types/dependent.md) compares terms by running them. By this theorem that cannot work for every term, it works for the ones that stop.

The diagonal is the one in [lawvere.md](lawvere.md), with `λx. D x b a` as the function without a fixed point.

## References

- H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, 1984, section 6.6, for the theorem of Scott from 1963.
- A. Church, *An unsolvable problem of elementary number theory*, 1936.

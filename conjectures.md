# Conjectures

Things that are easy to write down. The status is from December 2026, and a preprint is not the same thing as a theorem that people have checked.

| | question | status |
|---|---|---|
| [1](#1-weak-implies-strong) | does `WN` imply `SN` for every pure type system? | yes for β, by a 2026 preprint |
| [2](#2-a-sage-from-two-birds) | is there a fixed point combinator made of `B` and `M`? | no, by a 2026 preprint |
| [3](#3-higher-kinds-type-nothing-new) | does `Fω` type more terms than `F`? | no, claimed by a manuscript |
| [4](#4-the-koan) | is there an easy reason for `λ→` to terminate? | open, if it is a question |
| [5](#5-the-next-busy-beaver) | what is `BBλ(37)`? | not in the table |

## 1. Weak implies strong

```math
\forall P \in \mathrm{PTS}.\quad P \models \mathrm{WN} \implies P \models \mathrm{SN}
```

If every typable term has one way to stop, does every way stop? This is the Barendregt–Geuvers–Klop conjecture. All the known systems that are not strongly normalizing are not weakly normalizing either.

The statement is written in Lean in [pts.lean](pts.lean), together with the easy direction. In September 2026 [a preprint](https://github.com/openai/math/tree/main/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026) written by an OpenAI model claims a proof for β. The repository says that some of its results may have issues. With η it is still open.

- [TLCA open problem 9](https://tlca.di.unito.it/opltlca/opltlcasu16.html)

## 2. A sage from two birds

```math
B\,x\,y\,z = x\,(y\,z) \qquad M\,x = x\,x \qquad \exists \Theta \in \{B, M\}^{+}.\; \Theta\,x = x\,(\Theta\,x)\;?
```

`M (B x M)` is a fixed point of any `x`, see [mockingbird.md](mockingbird.md). The question is about taking the `x` out. Asked by Smullyan in 1985.

If the equality is replaced by `Θ x ⟶* x (Θ x)` the answer is no, by Statman and by McCune and Wos. For the equality, Takuma Imamura has [a preprint](https://arxiv.org/abs/2609.21765) from September 2026 where the answer is also no, by following the occurrences of `x` along a reduction.

- [TLCA open problem 4](https://tlca.di.unito.it/opltlca/opltlcasu11.html)

## 3. Higher kinds type nothing new

```math
\{\, |M| : M \in F_\omega \,\} = \{\, |M| : M \in F \,\}\;?
```

`Fω` has functions from types to types, `F` does not. Erase the types and look only at the untyped term that is left, `|M|`. Urzyczyn conjectured that `Fω` gives nothing new. A proof was published in 1997 and it was wrong.

There is [a manuscript](https://github.com/Galuisss/papers) by Xuyang Peng claiming the collapse. I did not find a review of it.

- [TLCA open problem 12](https://tlca.di.unito.it/opltlca/opltlcasu19.html)

## 4. The koan

```math
\#\, :\, \Lambda_{\to} \to \mathrm{Ord} \qquad M \longrightarrow_\beta N \implies \#M > \#N
```

Assign ordinals to the terms of the simply typed λ-calculus, such that each step goes down, in an *easy* way. It is attributed to Gödel, and in the list Barendregt calls it a koan, because "easy" is not a definition.

The length of the longest reduction is an answer, and a useless one, it needs to know that there is a longest reduction. The proof in [halts.lean](halts.lean) has no number going down either. It works, but it does not say *what* is running out.

- [TLCA open problem 26](https://tlca.di.unito.it/opltlca/opltlcasu33.html)

## 5. The next busy beaver

```text
BBλ(33) = 1812
BBλ(34) = 327686                     5 · 2^2^2^2 + 6
BBλ(35) = 38127987424941             5 · 3^3^3 + 6
BBλ(36) = 5 · 2^2^2^3 + 6            78 digits
BBλ(37) = ?
```

The function is not computable, so at some point each value needs an idea. The entry [A333479](https://oeis.org/A333479) stops at 36. For 38 there is the lower bound `10^19729`, from the numeral `2^2^2^2^2`. See [busy_beaver.md](busy_beaver.md).

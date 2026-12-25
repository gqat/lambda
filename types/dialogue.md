# System T is continuous

A program of type `(ℕ → ℕ) → ℕ` gets a whole function `α : ℕ → ℕ`, infinitely many numbers, and answers after reading finitely many of them. The proof is in [dialogue.lean](dialogue.lean), checked by Lean.

**Theorem.** For every closed `t : (ι ⇒ ι) ⇒ ι` of Gödel's System T and every α, there is a finite list I of numbers such that for every β

```math
(\forall i \in I.\; \beta\, i = \alpha\, i) \;\implies\; [\![ t ]\!]\, \beta = [\![ t ]\!]\, \alpha
```

Here ⟦t⟧ is the plain reading, ι is ℕ and `A ⇒ B` is all functions from A to B. Plenty of those functions are not continuous. The ones a program can write are. It follows that β only has to agree with α on the first m places, for some m.

The terms are built with application from `zero`, `succ`, `K`, `S` and primitive recursion `R`.

```text
K x y = x        S x y z = x z (y z)        R f x 0 = x        R f x (n + 1) = f n (R f x n)
```

## Conversations

A program that reads α is having a conversation with it. Write down every way the conversation could go and you get a tree.

```text
d ::= leaf n          the answer is n
    | ask i next      what is α i? for the reply j go on with next j
```

`run d α` follows the branches that α picks. The tree may branch infinitely, one subtree per reply, but every path ends. So by induction on d, `run d` looks at α only in the places on the path it takes. That is continuity for anything a tree computes. What is left is to find a tree for `t`.

## Run the program on trees

Give the terms a second meaning, where a number is replaced by a tree that computes it.

```math
[\![ \iota ]\!]' = \mathsf{Tree}\; \mathbb{N} \qquad [\![ A \Rightarrow B ]\!]' = [\![ A ]\!]' \to [\![ B ]\!]'
```

`zero` is `leaf 0`. `succ` adds one at every leaf. `K`, `S` and application stay as they are. `R` has to recurse on a number it only has as a tree, so it goes down to each leaf, and recurses on the number found there. When the result is a function, this is done argument by argument.

The input is then not α but the program that asks.

```text
generic d  =  d, with every leaf n replaced by  ask n leaf
```

First find out n, then ask for α n. The tree of `t` is `⟦t⟧' generic`, built without knowing any α.

## The two agree

Fix α. Relate the two meanings by recursion on the type.

```math
\begin{aligned}
n \sim_{\iota} d \;&\iff\; n = \mathsf{run}\; d\; \alpha \\
f \sim_{A \Rightarrow B} F \;&\iff\; \forall x, X.\;\; x \sim_A X \implies f\, x \sim_B F\, X
\end{aligned}
```

By induction on the term, `⟦t⟧ ~ ⟦t⟧'`. Also `α ~ generic`, asking α is the same as using α. Together, `⟦t⟧ α = run (⟦t⟧' generic) α`, and the right side is a tree talking with α. ∎

## Watch it read

The list I is `asked`, the questions on the path that α picks. Lean computes it. With `α i = i + 2`,

```text
program                                        answer    reads α at
λα. 17                                         17        nothing
λα. α 3                                        5         3
λα. α (α 0)                                    4         0, 2
λα. α applied α 0 times to 0                   4         0, 0, 2
```

The last one is `R (K α) 0 (α 0)`, so how often it loops is itself read from α. It asks for α 0 twice. Change α anywhere outside {0, 2} and the answer is still 4, change it at 2 and it moves.

The list depends on α. `λα. α (α 0)` reads at α 0, and that can be anywhere.

## What exactly is checked

The theorem is `continuity`, and `modulus` is the form with the first m places. The first uses no axioms, the second only `propext`. The statement is about the functions that terms denote. No evaluator is defined here, so `asked` is what the tree asks, not a trace of some machine.

## References

- M. Escardó, [*Continuity of Gödel's system T definable functionals via effectful forcing*](https://martinescardo.github.io/dialogue/dialogue.lagda), 2013. The dialogue trees, the generic input and the logical relation are from there, where it is written in Agda, and it also gets uniform continuity on binary α. Here the relation is taken at one α at a time, so no oracle has to be added to the language, and `R` passes the counter to f. The theorem itself is much older, the paper calls it well known.

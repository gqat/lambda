# Parallel or is not a program

A function that says true as soon as one of its two arguments does, even if the other one never answers. It is a fine function, and no program computes it. The proof is in [parallel_or.lean](parallel_or.lean), checked by Lean.

The language is the simply typed λ-calculus with one base type, `true`, `false`, `if` and recursion `fix`. A boolean is `true`, `false` or ⊥, no answer.

```text
por        ⊥       true    false
⊥          ⊥       true    ⊥
true       true    true    true
false      ⊥       true    false
```

It only gets more answers when its arguments do, so it is monotone, and on three values that is all that continuity asks. Still not definable.

**Theorem.** There is no closed term `M : o → o → o` with

```text
M true ⊥ = true        M ⊥ true = true        M false false = false
```

## Three runs at once

Run a program three times, side by side, and relate the three results like this.

```math
R(x, y, z) \iff x = \bot \;\lor\; y = \bot \;\lor\; x = y = z
```

At `A → B`, three functions are related when they send related arguments to related results. Every term is related to itself, by induction on the term. The interesting case is `if M then N else K`: if the first or the second run has no `M`, it has no result, and otherwise all three have the same `M` and take the same branch.

`fix` is free. ⊥ is related at every type, so f(⊥), f(f(⊥)) and so on are too.

Now give `M` these.

```text
              run 1     run 2     run 3
first         true      ⊥         false      related, run 2 has ⊥
second        ⊥         true      false      related, run 1 has ⊥
result        true      true      false      not related
```

So `M` is not `por`. ∎

## What there is instead

```text
                                         true ⊥    ⊥ true    false false
por                                      true      true      false
λx y. if x then true else y              true      ⊥         false
λx y. if y then true else x              ⊥         true      false
λx y. true                               true      true      true
```

Any two of the three, never all of them. To get `false false` right and still say true, a program has to look at one argument first, and if that one is ⊥ it waits forever. Taking turns with `fix` does not help, `turns` in the file tries.

## What exactly is checked

The meaning of a term is a Lean function, and `fix` unrolls `n` times, `fⁿ ⊥`. Lean proves the theorem for these approximations, for every `n`, and also when each of the three answers is allowed its own `n`, since more unrolling never takes an answer back.

That the limit of the approximations is the usual Scott semantics of this language, and that the semantics agrees with running the program, is standard and not proved here.

## References

- A. Bucciarelli, [*Degrees of parallelism in the continuous type hierarchy*](https://www.di.ens.fr/reports/1995/liens-95-17.A4.pdf), LIENS-95-17, 1995. The relation above is its definition 3 with n = 3, A = {1, 2}, B = {1, 2, 3}, and the argument is the case k = 2 of its proposition 3. It credits these relations to K. Sieber, *Reasoning about sequential functions via logical relations*, 1992, and for parallel or it cites G. Plotkin, *LCF considered as a programming language*, 1977.

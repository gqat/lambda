# Fixpoint

One type, two readings. In OCaml it is recursion, in Lean it is a contradiction. The code is in [fixpoint.ml](fixpoint.ml) and [fixpoint.lean](fixpoint.lean).

```math
S \;\cong\; S \to \alpha
```

## As a program

Only half of it is needed, that `S → α` goes into `S` and comes back the same. With `S` a term can receive itself, so `x x` has a type.

```text
ω    =  λx. x x                          : S → α
Ω    =  ω ω                              : α
Y f  =  (λx. f (x x)) (λx. f (x x))      : α

Ω    ⟶  Ω
Y f  ⟶  f (Y f)
```

OCaml evaluates the argument first, where `Y f` would unfold forever, so there it becomes

```text
Z f  =  (λx. f (λv. x x v)) (λx. f (λv. x x v))
```

and `factorial` works without a single `let rec`.

## As a proof

Read `α` as a proposition. Then `S` is a sentence that says "if I am true, then α".

```math
\frac{S \cong (S \to \alpha)}{\Omega : \alpha}
```

This is Curry's paradox, and nothing about `α` was used. Choose `False` and the logic is gone. So Lean does not accept this as an inductive type, because `S` shows up to the left of an arrow. The Lean file takes it as a hypothesis, and proves that

```text
Self False  →  False
Self Bool   →  False        // not has no fixed point
```

The price of a consistent logic is that somebody has to say no to `x x`.

## References

- H. B. Curry, *The inconsistency of certain formal logics*, 1942.

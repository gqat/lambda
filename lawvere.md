# Lawvere's fixed point theorem

Cantor's diagonal argument and the Y combinator are the same construction read in two directions. The Lean proofs are in [lawvere.lean](lawvere.lean).

## The theorem

```math
(\exists e : A \to (A \to B),\; \forall g : A \to B,\; \exists a : A,\; e\; a = g) \;\Longrightarrow\; \forall f : B \to B,\; \exists b : B,\; f\; b = b
```

Given `f : B → B`, twist the diagonal of `e` by `f`:

```math
g : A \to B, \qquad g\; x = f\; (e\; x\; x)
```

Because `e` is surjective, `e a = g` for some `a : A`. Applying both sides to `a` makes `b = e a a` a fixed point of `f`:

```math
e\; a\; a \;=\; g\; a \;=\; f\; (e\; a\; a)
```

## The same shape as Y

The diagonal `λx. f (e x x)` is the half-term inside `Y = λf. (λx. f (x x)) (λx. f (x x))` from [fixpoint.ml](fixpoint.ml) and [fixpoint.lean](fixpoint.lean):

```text
untyped Y        half = λx. f (x x)             fix = half half
fixpoint.lean    half = λx. f (unroll x x)      fix = half (roll half)
lawvere.lean     g    = λx. f (e x x)           fix = e a a              (e a = g)
```

In untyped λ-calculus every term can be applied to itself, so `e` is the identity and `a` is `half`. In [fixpoint.lean](fixpoint.lean), `unroll : S → (S → B)` has a right inverse `roll` with `unroll (roll g) = g`, which picks `a = roll g` constructively so that `unroll a a` reduces to `half (roll half)`. Lawvere drops `roll` and keeps only surjectivity.

## Contrapositive

Read backwards, if `B` has an endomap `f : B → B` with no fixed point (`∀ b, f b ≠ b`), then no `e : A → (A → B)` can be surjective: for every candidate `e`, the diagonal `g x = f (e x x)` disagrees with `e x` at `x`.

```text
A → (A → Prop)      B = Prop    f P = ¬P        Cantor's theorem
Nat → (Nat → Bool)  B = Bool    f b = not b     no surjection ℕ → (ℕ → Bool)
Nat → (Nat → Nat)   B = Nat     f n = n + 1     no surjection ℕ → (ℕ → ℕ)
```

Even the `Prop` case needs no classical axioms or `propext`: an equality `(¬P) = P` transports in both directions between `¬P` and `P`, giving `¬P` via `fun hp => h.mpr hp hp` and then `False`.

## References

- F. William Lawvere, "Diagonal arguments and cartesian closed categories", *Category Theory, Homology Theory and their Applications II*, Lecture Notes in Mathematics 92, Springer (1969), pp. 134–145.

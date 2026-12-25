# Lawvere

Cantor and the Y combinator are the same trick. The proofs are in [lawvere.lean](lawvere.lean).

**Theorem.** If some `e : A → (A → B)` is surjective, then every `f : B → B` has a fixed point.

Take the diagonal of `e` and put `f` on it.

```math
g\, x = f\,(e\, x\, x)
```

`e` is surjective, so `g` is `e a` for some `a`. Now ask `g` about `a`.

```math
e\, a\, a \;=\; g\, a \;=\; f\,(e\, a\, a) \qquad \blacksquare
```

## Forwards

In the untyped λ-calculus every term is also a function on terms, `e` is not even there.

```text
Y f           λx. f (x x)           applied to itself
fixpoint      λx. f (unroll x x)    applied to its own roll
lawvere       λx. f (e x x)         applied to the a that e has for it
```

See [fixpoint.md](fixpoint.md).

## Backwards

If some `f` has no fixed point, then no `e` is surjective.

```text
f P = ¬ P        A → (A → Prop)       Cantor
f b = not b      ℕ → (ℕ → Bool)
f n = n + 1      ℕ → (ℕ → ℕ)
```

So the functions `ℕ → Bool` do not fit in a list, and `Y` finds fixed points, for the same reason. One of them has the surjection and the other one has the `f`.

None of the proofs uses an axiom.

## References

- F. W. Lawvere, *Diagonal arguments and cartesian closed categories*, 1969.

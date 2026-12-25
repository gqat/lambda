# Mockingbird

Combinators as birds, from the forest of Raymond Smullyan. The proofs are in [mockingbird.lean](mockingbird.lean).

```text
B x y z  =  x (y z)      bluebird
M x      =  x x          mockingbird
L x y    =  x (y y)      lark
```

A bird `x` is fond of `y` when `x y = y`.

## Everyone is fond of someone

```text
M (B x M)  =  B x M (B x M)  =  x (M (B x M))
```

So `M (B x M)` is a fixed point of `x`, for any `x`, and only two birds were needed. This is `Ω` with an `x` in the middle.

```math
\forall x.\; \exists y.\; x\, y = y
```

## Is there a sage?

A sage is a single bird `Θ` such that `Θ x` is a fixed point of `x`, for every `x`.

```math
\exists \Theta.\; \forall x.\; x\, (\Theta\, x) = \Theta\, x
```

The quantifiers moved. With a lark it is easy, `Θ = B M L`, because `B M L x = M (L x) = L x (L x) = x (L x (L x))`.

With only `B` and `M`, there is an `x` stuck in the middle of `M (B x M)`, and nobody around who can take it out. Smullyan asked if there is another way in 1985. See [conjectures.md](../conjectures.md).

## References

- R. Smullyan, *To Mock a Mockingbird*, 1985.

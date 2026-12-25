# Seven trees in one

A binary tree is empty, or a root with two subtrees. There is a bijection between trees and seven-tuples of trees that only looks at the tops of its input. The code is in [seven_trees.hs](seven_trees.hs).

```math
T \cong 1 + T^2
```

## The nonsense

Pretend that `T` is a number. Then `T² − T + 1 = 0`, so `T` is a primitive sixth root of 1, `T⁶ = 1` and `T⁷ = T`. The first conclusion is false, there are a lot more than one six-tuple of trees. The second one is true.

## Without the nonsense

There is no minus for sets. What is left is one move and its inverse, which is to look at the root of one tree in a product of `k > 0` of them.

```math
T^k \cong T^{k-1} + T^{k+1}
```

The sum says which case it was, empty or not. Twenty of these moves go from `T⁷` to `T`.

```text
                  T⁷
4 splits       →  T³ + T⁵ + T⁶ + T⁷ + T⁸
2 splits       →  T + T³ + T⁴ + T⁵ + T⁶ + T⁷ + T⁸
4 joins        →  T + T⁴ + T⁷
4 splits       →  1 + T + T² + T³ + T⁴ + T⁵ + T⁷
2 joins        →  1 + T + T² + T³ + T⁵
4 joins        →  T
```

The first three lines add `T + T⁴` next to `T⁷`, the last three take `T⁴ + T⁷` away from next to `T`. In both there is some power that helps and comes back unchanged, `T³` in the first and `T⁵` in the second.

```math
\begin{aligned}
T^3 &\cong T^2 + T^4 \cong T + T^3 + T^4 \\
T^5 &\cong T^4 + T^6 \cong T^4 + T^5 + T^7
\end{aligned}
```

It has to be a positive power, because `1` has no root to look at. Lower every exponent by one, as for `T⁶ ≅ 1`, and the fourth line wants to split `1`.

## The function

Each move is a bijection, so all twenty together are one, `seven : T⁷ → T`, and `unseven` runs them backwards.

How far down does it look? Run it on seven unknown trees, and every time a move needs to know whether one of them is empty, do both cases. This ends with a table of eleven cases `p ↦ q`, where `p` is seven patterns and `q` is one, with the same unknowns. Nothing below the fourth level is looked at, it is only moved.

```text
(0, 0, 0, 0, 0, 0, 0)        ↦  0
(0, 0, 0, 0, 0, 0, [0,0])    ↦  [0,0]
```

## What is known

| | |
|---|---|
| `seven` is a bijection | proved, a composite of bijections |
| eleven cases, four levels | computed, for all trees |
| both round trips, and the table is the same function | tested up to a size |
| such a map `P(T) ≅ Q(T)` exists just when `P = Q` follows from `T = 1 + T²` with `+`, `×` and no minus | Blass, Theorem 3 |

By the last row there is no such map for `T² ≅ T`, although both sets are countable, and `T^k ≅ T` needs `k ≡ 1 (mod 6)`.

Blass gives a map with the same count of cases and the same depth, and says that it comes from twenty steps of this shape, four, two, four and then the same again, without writing them out. The steps here are one way to do that. The map is not literally the one in the paper.

## References

- A. Blass, [Seven trees in one](https://arxiv.org/abs/math/9405205), Journal of Pure and Applied Algebra, 1995.

# Reduction graphs

All the ways to reduce a term, at once. The code is in [graphs.ml](graphs.ml) and it draws this:

![A cube, a copied redex, an infinite ladder, the loop of Ω, two loops with a way out, and a ray](graphs.svg)

A vertex is a term, up to α. There is an edge `M → N` when some β step turns `M` into `N`, and the graph of `M` has everything that `M` reaches. The ring is where it starts, green is a normal form.

Two different redexes can give the same term, as the two in `I (I I)`, both give `I I`. That is drawn as one edge, the graph remembers where a term can go and not how.

## Cubes and ladders

In `x M N` the `x` is in the way, no redex has a piece of `M` and a piece of `N`. So a step changes one side and leaves the other one alone, and the graph of `x M N` is the product of the graphs of `M` and `N`.

```text
x M N  →  x M′ N     when M → M′
x M N  →  x M N′     when N → N′
```

The same goes for `x M₁ … Mₙ`. With `n` times `I I`, each one is reduced or not, and that is the `n`-cube, with `2ⁿ` vertices and `n 2ⁿ⁻¹` edges.

`ω₃ = λx. x x x`, and `ω₃ ω₃` only reaches terms `ω₃ ω₃ … ω₃`. `ω₃` is normal, so the only redex is the first pair, and reducing it adds one more `ω₃`. The graph is a ray. A ray times an edge is a ladder that never ends.

Redexes that are not apart need not make a cube. In `(λx. x x) (I I)` there are two, but the outer one copies the inner one, so one way to `I` has three steps and the other has four.

## Loops

`Ω` steps to itself. `K I Ω` can go around that loop as long as it likes, and still has a normal form two steps away.

## What all of them share

Any two vertices have a common reduct, and there is at most one normal form. This is [Church–Rosser](../theorems/confluence.md), for infinite graphs too. A graph can have no normal form, as `Ω`.

The code builds the finite graphs whole and counts them. It checks both properties on the graphs of the examples, and of every closed term with at most 12 nodes whose graph fits in 100 vertices. Of the infinite ones it only draws the beginning.

## References

- M. Venturini Zilli, [*Reduction graphs in the lambda calculus*](https://doi.org/10.1016/0304-3975(84)90002-1), Theoretical Computer Science 29, 1984.

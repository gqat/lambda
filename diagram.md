# Diagrams

A term without names or numbers. The code is in [diagram.ml](diagram.ml) and it draws this:

![I, K, S, 2, ω, Y, Ω and 2 2 2 2 as diagrams](diagram.svg)

```text
λ. M     a horizontal bar on top of M
n        a line that hangs from the bar of its λ
M N      M and N side by side, their leftmost lines linked
```

A bound variable is not really a name or a number, it is an edge from the variable to its λ. Here the edge is what gets drawn, so α-equivalent terms are the same picture.

Some things are easier to see. In `K` the second bar has nothing hanging from it, that is the argument it throws away. `Ω` is `ω` next to itself, and stays like that forever. `2 2 2 2` is a small drawing, but its normal form has 65536 applications.

## References

- J. Tromp, [*Lambda Diagrams*](https://tromp.github.io/cl/diagrams.html), where the notation is from.

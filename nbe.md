# Normalization by evaluation

To normalize a term, run it, then ask the result what it looks like. The code is in [nbe.ml](nbe.ml).

```math
\mathrm{nf}(M) \;=\; \mathrm{quote}_0\,(\llbracket M \rrbracket_{\varnothing})
```

## Syntax

```text
Term     M, N ::= n | λ. M | M N          // n is an index, from the inside
Value    V, W ::= ⟨ρ, λ. M⟩ | s
Neutral  s    ::= xₗ | s V                // l is a level, from the outside
Env      ρ    ::= ∅ | ρ, V
```

## Evaluation

```math
\begin{aligned}
\llbracket n \rrbracket_\rho &= \rho(n) \\
\llbracket \lambda.\, M \rrbracket_\rho &= \langle \rho,\, \lambda.\, M \rangle \\
\llbracket M\; N \rrbracket_\rho &= \llbracket M \rrbracket_\rho \cdot \llbracket N \rrbracket_\rho
\end{aligned}
\qquad
\begin{aligned}
\langle \rho,\, \lambda.\, M \rangle \cdot V &= \llbracket M \rrbracket_{\rho, V} \\
s \cdot V &= s\; V
\end{aligned}
```

## Reading back

```math
\begin{aligned}
\mathrm{quote}_k\,\langle \rho,\, \lambda.\, M \rangle &= \lambda.\, \mathrm{quote}_{k+1}\,(\llbracket M \rrbracket_{\rho, x_k}) \\
\mathrm{quote}_k\,(x_l) &= k - l - 1 \\
\mathrm{quote}_k\,(s\; V) &= (\mathrm{quote}_k\, s)\; (\mathrm{quote}_k\, V)
\end{aligned}
```

Evaluation never goes under a λ. `quote` does, by calling the function with a variable nobody has seen, and looking at what comes out.

An index changes when the term moves, a level does not. Values move all the time, so values get levels, and there is no shift in the whole file.

This one is for β. Reading back every function as `λx. V x`, guided by its type, would also give η, and that is the version in Berger and Schwichtenberg.

## References

- U. Berger, H. Schwichtenberg, *An inverse of the evaluation functional for typed λ-calculus*, 1991.

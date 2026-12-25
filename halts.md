# Halts

Every closed well-typed program of the simply typed λ-calculus halts. The proof is in [halts.lean](halts.lean), checked by Lean.

```math
\varnothing \vdash M : A \;\implies\; \exists v.\; \varnothing \vdash M \Downarrow v
```

This is about a call-by-value evaluator that stops at a λ. It says nothing about reducing under one, or about every reduction order.

## Induction is not enough

```math
\frac{\rho \vdash M \Downarrow \langle \rho', \lambda.\, K \rangle \qquad \rho \vdash N \Downarrow v \qquad \rho', v \vdash K \Downarrow w}{\rho \vdash M\; N \Downarrow w}
```

By induction `M` halts and `N` halts. But `K` came out of running `M`, it is not a subterm of `M N`, so there is no hypothesis about it.

## Ask for more

Say what it means for a value to be good, by recursion on the type.

```math
\begin{aligned}
\llbracket \mathbb{B} \rrbracket &= \{\mathsf{true}, \mathsf{false}\} \\
\llbracket A \to B \rrbracket &= \{\, \langle \rho, \lambda.\, M \rangle \;\mid\; \forall a \in \llbracket A \rrbracket.\; \exists b \in \llbracket B \rrbracket.\; \rho, a \vdash M \Downarrow b \,\}
\end{aligned}
```

A good function is one that halts on good arguments. Then the stronger statement does go by induction on the typing.

```math
\Gamma \vdash M : A \;\land\; \rho \in \llbracket \Gamma \rrbracket \;\implies\; \exists v \in \llbracket A \rrbracket.\; \rho \vdash M \Downarrow v
```

The application case, the one that was stuck, is now one line, because the hypothesis about `M` is exactly that its body halts.

## The other side

```text
Ω = (λx. x x) (λx. x x)

Ω_diverges    ¬ ∃ v, ∅ ⊢ Ω ⇓ v
Ω_untypable   ¬ ∃ A, ∅ ⊢ Ω : A
```

The second one is free, a type would make it halt.

## References

- W. W. Tait, *Intensional interpretations of functionals of finite type I*, 1967.
- J.-Y. Girard, Y. Lafont, P. Taylor, *Proofs and Types*, 1989.

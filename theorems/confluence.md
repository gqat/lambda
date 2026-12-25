# Confluence

No matter which β-redexes you reduce first, two paths from the same term can always meet again. The proof is in [confluence.lean](confluence.lean), checked by Lean.

```math
M \longrightarrow^* N_1 \;\land\; M \longrightarrow^* N_2 \;\implies\; \exists K.\; N_1 \longrightarrow^* K \;\land\; N_2 \longrightarrow^* K
```

Normal forms are unique as a corollary: a normal form reduces only to itself, so two normal forms reached from the same term must be equal.

## One step is not a diamond

The natural first try is to prove the diamond property for one-step reduction `⟶` and tile it into a grid. That fails immediately, because β-reduction can copy a redex before it is contracted.

Take `M = (λx. x x) ((λy. y) z)` and contract either redex.

```text
M   =  (λx. x x) ((λy. y) z)
N₁  =  ((λy. y) z) ((λy. y) z)     outer β, copies the inner redex
N₂  =  (λx. x x) z                 inner β
```

`N₂` reaches `z z` in one step, while `N₁` needs two. The sets of terms reachable from `N₁` and `N₂` in zero or one step are disjoint, so `⟶` fails even the reflexive diamond property (`step_not_diamond`).

## Parallel reduction

Allow any subset of the redexes already present in a term to contract at the same time.

```math
\frac{}{n \Rightarrow n}
\qquad
\frac{M \Rightarrow M'}{\lambda.\, M \Rightarrow \lambda.\, M'}
\qquad
\frac{M \Rightarrow M' \qquad N \Rightarrow N'}{M\, N \Rightarrow M'\, N'}
\qquad
\frac{M \Rightarrow M' \qquad N \Rightarrow N'}{(\lambda.\, M)\, N \Rightarrow M'[0 := N']}
```

Now the fork from `M` closes in one parallel step: `N₁ ⇛ z z` contracts both copies of `(λy. y) z` at once, and `N₂ ⇛ z z` contracts the outer redex.

## Complete development

Takahashi's trick avoids case-splitting on two independent derivations `M ⇛ N₁` and `M ⇛ N₂`. Define the complete development `M*` by contracting every redex already visible in `M`.

```math
\begin{aligned}
n^* &= n \\
(\lambda.\, M)^* &= \lambda.\, M^* \\
((\lambda.\, M)\, N)^* &= M^*[0 := N^*] \\
(M\, N)^* &= M^*\, N^* \qquad (M \text{ not a } \lambda)
\end{aligned}
```

Any redex left alone by `M ⇛ N` is still there in `N`, so it can be contracted afterward.

```math
M \Rightarrow N \;\implies\; N \Rightarrow M^*
```

The diamond property for `⇛` is then one line: given `M ⇛ N₁` and `M ⇛ N₂`, both reduce in one parallel step to `M*`.

## Back to one step

One-step reduction sits inside parallel reduction, and every parallel step can be serialized into a finite sequence of one-step reductions.

```math
\longrightarrow \;\subseteq\; \Rightarrow \;\subseteq\; \longrightarrow^*
```

So `⇛*` and `⟶*` are the same relation. Tiling the diamond for `⇛` gives the diamond property for `⇛*`, which is confluence for `⟶*`.

The Lean proof uses [de Bruijn indices](../terms/debruijn.md) with parallel renamings `Nat → Nat` and parallel substitutions `Nat → Term`. That avoids cutoff arithmetic and keeps the substitution lemma for `⇛` down to pointwise composition.

## References

- A. Church, J. B. Rosser, *Some properties of conversion*, 1936.
- M. Takahashi, *Parallel reductions in λ-calculus*, 1995.

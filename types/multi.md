# Multi types

A type that counts. If an argument is used twice, type it twice, and the typing derivation knows how long the program runs. The code is in [multi.ml](multi.ml).

## Types

```math
A, B ::= \mathsf{neutral} \mid \mathsf{abs} \mid M \to A
\qquad
M ::= [A_1, \ldots, A_n]
```

`M` is a multiset, so `[A, A]` is not `[A]`. These are intersection types where `A ∧ A` is not `A`. The two constants are called *tight*, they type what is left over in the end: `neutral` for a variable applied to things, `abs` for a λ that nobody applies.

## Rules

A judgement carries two counters, `(b, r)`.

```math
\frac{}{x : [A] \vdash^{(0,0)} x : A}\ \mathsf{ax}
\qquad
\frac{\Gamma_i \vdash^{(b_i, r_i)} M : A_i \quad (i = 1, \ldots, n)}{\uplus_i\, \Gamma_i \vdash^{(\Sigma b_i,\, \Sigma r_i)} M : [A_1, \ldots, A_n]}\ \mathsf{many}
```

Two rules are for the λ and the application that reduction consumes, and count in `b`.

```math
\frac{\Gamma, x : M \vdash^{(b,r)} N : A}{\Gamma \vdash^{(b+1,r)} \lambda x.\, N : M \to A}\ \mathsf{fun}_b
\qquad
\frac{\Gamma \vdash^{(b,r)} N : M \to A \quad \Delta \vdash^{(b',r')} L : M}{\Gamma \uplus \Delta \vdash^{(b+b'+1,\, r+r')} N\, L : A}\ \mathsf{app}_b
```

Two are for the ones that stay in the normal form, and count in `r`. In `fun_r` both `A` and everything in `M` are tight.

```math
\frac{\Gamma, x : M \vdash^{(b,r)} N : A}{\Gamma \vdash^{(b,r+1)} \lambda x.\, N : \mathsf{abs}}\ \mathsf{fun}_r
\qquad
\frac{\Gamma \vdash^{(b,r)} N : \mathsf{neutral}}{\Gamma \vdash^{(b,r+1)} N\, L : \mathsf{neutral}}\ \mathsf{app}_r
```

There is no weakening, `M` is exactly the uses of `x`, and it can be empty. In `app_r` the argument is not typed at all, head reduction never goes in there.

## What the numbers mean

A derivation is *tight* when its type and every type in its context are tight. The head size of a head normal form counts its λ and applications, not looking inside the arguments.

```math
|x| = 0 \qquad |\lambda x.\, N| = |N| + 1 \qquad |N\, L| = |N| + 1
```

**Theorem** (Accattoli, Graham-Lengrand and Kesner, theorems 3.7 and 3.11).

1. If `Γ ⊢ M : A` is tight, with counters `(b, r)`, then head reduction takes `M` to a head normal form in exactly `b/2` steps, and its head size is `r`.
2. If head reduction takes `M` to a head normal form `N` in `k` steps, then there is a tight derivation for `M` with counters `(2k, |N|)`.

So a term has a tight derivation exactly when it has a head normal form, and no algorithm decides which terms those are.

## Twice

`δ I = (λx. x x) I` takes two steps to `I`. The `x` is used twice, as a function and as an argument, so `I` is typed twice, in two different ways. With `T = [abs] → abs`:

```math
\frac{
  \dfrac{x : [T, \mathsf{abs}] \vdash^{(1,0)} x\, x : \mathsf{abs}}
        {\vdash^{(2,0)} \lambda x.\, x\, x : [T, \mathsf{abs}] \to \mathsf{abs}}
  \qquad
  \vdash^{(1,0)} I : T
  \qquad
  \vdash^{(0,1)} I : \mathsf{abs}
}{
  \vdash^{(4,1)} (\lambda x.\, x\, x)\, I : \mathsf{abs}
}
```

`b = 4` is two steps, `r = 1` is the λ of the answer. The first `I` will be applied, the second will be the result.

## Building one

The program goes the way the second half of the proof goes.

1. Reduce `M` to its head normal form, remembering the terms on the way.
2. Type the normal form, with `ax`, `app_r` and `fun_r` only.
3. Walk back. From a derivation of the reduct make one of the redex: cut the derivation of `N[L/x]` where `L` was put in, which gives one derivation of `N` and one of `L` for each use.

A derivation here does not mention the term, so the piece that typed `L` under some λs types `L` outside them with nothing to shift. When `x` is not used there are no pieces, and `L` is never typed, so `K I Ω` is fine.

Then a second function checks the derivation against `M`. It never reduces and never substitutes, and the counters are its own.

## What is checked

The theorem is cited, not proved here. The program checks instances: the examples, all closed terms up to 12 symbols, and all terms up to 9 symbols with two free variables, each time the ones that reach a head normal form in 100 steps. For those the derivation is tight, `b` is twice the number of steps, `r` is the head size, and the type says whether the normal form is neutral. This is the second half of the theorem. The first half speaks about every tight derivation, and the program only looks at the ones it has built, plus one written by hand.

The numeral towers are there to see the numbers grow: `3 2 2 I` is a few symbols and `b = 1946`.

Atomic types are in the paper and left out here, building a tight derivation never needs one.

## References

- B. Accattoli, S. Graham-Lengrand, D. Kesner, [*Tight typings and split bounds*](https://arxiv.org/abs/1807.02358), 2018.

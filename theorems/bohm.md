# Böhm's theorem

Two different normal forms can be told apart from the outside, by what they do with arguments. The code is in [bohm.ml](bohm.ml), it computes the arguments.

**Theorem** (Böhm, 1968). Let `M` and `N` be closed β-normal forms with `M ≢βη N`. There are closed `P₁ … Pᵣ` with

```math
M\; P_1 \cdots P_r \longrightarrow_\beta^* \lambda x.\, \lambda y.\, x
\qquad
N\; P_1 \cdots P_r \longrightarrow_\beta^* \lambda x.\, \lambda y.\, y
```

```text
M      x (x x) x                  under λx
N      x (x x x x x x) x          under λx
P⃗      T8 I×6 π0/8 I×2 K13·false I×4 K8·true
```

## Three kinds of argument

```math
\begin{aligned}
T_n &= \lambda a_1 \ldots a_n\, f.\; f\; a_1 \cdots a_n && \text{a tupler} \\
\pi^n_i &= \lambda a_1 \ldots a_n.\; a_i && \text{a selector} \\
K^n B &= \lambda a_1 \ldots a_n.\; B && \text{a constant}
\end{aligned}
```

The output of the program writes `T8` for a tupler, `π0/8` for the selector of the first of 8, `K13·false` for a constant, and `I` for `λx. x` where the argument is thrown away anyway.

## One value for each variable

A normal form is `λx₁ … xₙ. h M₁ … Mₖ`, a head `h` and more normal forms. To go into `Mᵢ` it is tempting to replace `h` by a selector. That breaks when `h` is the head again further down and has to do something else there.

So no variable is ever a selector. Over all the nodes of the two terms, take the largest number of arguments and the largest number of λs, maybe from different nodes, and let `b` be larger than their sum. The variable of level `l`, counting the λs from the outside starting at 0, becomes the tupler `Tₜ` with `t = b (l + 1)`. It only packs what it gets, and waits for `f` to say what to do with the package. Each occurrence gets its own `f`, later.

```math
T_t\; M_1 \cdots M_k \quad\text{waits for}\quad d = t - k + 1 \quad\text{more arguments}
```

Since `0 ≤ k < b`, we have `b l < d − 1 ≤ b (l + 1)`. The number `d` alone says which variable the head is, and then how many arguments it has.

## The proof

Compare `M` and `N` from the root. On the way down the two sides are always β-normal and never βη-equal.

**The λs.** If one side has fewer, η-expand it, from `R` to `λy. R y`. Nothing is lost, given the next argument `P` both become `R P`. With `n` λs on both sides, the first `n` arguments are the tuplers for those variables. The new variables are arguments of the head, so `k` stays below `b`.

**Different `d`.** The heads are different, or they are the same with different numbers of arguments. Say `M` waits for `d`, `N` waits for `d′`, and `d < d′`. Pass `z₁ … z_d′`.

```math
\begin{aligned}
T_t\; \vec M\; z_1 \cdots z_{d'} &\longrightarrow^* z_d\; \vec M\; z_1 \cdots z_{d-1}\; z_{d+1} \cdots z_{d'} && k + d' - 1 \text{ arguments} \\
T_{t'}\; \vec N\; z_1 \cdots z_{d'} &\longrightarrow^* z_{d'}\; \vec N\; z_1 \cdots z_{d'-1} && k' + d' - 1 \text{ arguments}
\end{aligned}
```

The two sides call different arguments. Make `z_d` the constant of that many arguments which returns `λx y. x`, make `z_d′` the one that returns `λx y. y`, and we are done. The case `d′ < d` is the mirror image.

**Same `d`.** The head and `k` are the same, so some `Mᵢ` differs from `Nᵢ`. With "differs" meaning not βη-equal: if every `Mᵢ ≡βη Nᵢ`, then `M ≡βη N`, and it is not. Pass `d − 1` unused arguments and then `πᵢ`.

```math
T_t\; M_1 \cdots M_k\; z_1 \cdots z_{d-1}\; \pi^t_i \;\longrightarrow^*\; M_i
```

The other side gives `Nᵢ`, under the same variables with the same values, so compare those two in the same way.

**It ends.** `Mᵢ` and `Nᵢ` are parts of the two terms, or one is a part and the other is a variable added by η. Either way the sum of the two sizes goes down, and it cannot go down forever. ∎

## So βη is as far as it goes

Add `M = N` to the λ-calculus as one more equation. Then any two terms `P` and `Q` are equal.

```math
P \equiv (\lambda x\, y.\, x)\; P\; Q \equiv M\; \vec P\; P\; Q = N\; \vec P\; P\; Q \equiv (\lambda x\, y.\, y)\; P\; Q \equiv Q
```

## What is checked

The program computes `P⃗` for a few pairs where the same variable is the head at several depths, and for every ordered pair of different closed βη-normal forms with at most 6 λs and variables. It also takes terms with λs that η would remove, like `λx y₁ … y₇. x y₁ … y₇` against `λx. x x`, since those λs eat arguments too. Each answer is checked by normalizing `M P⃗` and `N P⃗`.

The tuplers are large, `b` times the depth. There are shorter arguments, this program does not look for them.

## References

- C. Böhm, *Alcune proprietà delle forme normali nel λK-calcolo*, 1968, cited through the next one.
- H. Barendregt, [*Gems of Corrado Böhm*](https://arxiv.org/abs/1812.02243), 2020.
- B. Lynn, [*Böhm's Theorem*](https://crypto.stanford.edu/~blynn/lambda/bohm.html), with the tupler trick in Haskell.

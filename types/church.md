# Church encodings

A number is what it does, `n` is doing something `n` times. The code and the proofs are in [church.lean](church.lean).

```math
\mathrm{Church} \;=\; \forall \alpha : \mathrm{Type}.\; (\alpha \to \alpha) \to \alpha \to \alpha
```

```text
zero     = λα f x. x
succ n   = λα f x. f (n α f x)
add  m n = λα f x. m α f (n α f x)
mul  m n = λα f x. m α (n α f) x
exp  m n = λα f x. n (α → α) (m α) f x
```

## The type is too large

In [System F](system_f.md) `Church` is a type like the others, so a number can be used to build numbers, `exp m n = n Church (mul m) one`. In Lean `∀ α : Type` lives one universe above `Type`, and `n Church` is an error.

`exp` survives because `α → α` is still in `Type`. `m α` turns `f` into `f` done `m` times, and doing that `n` times gives `m ^ n`.

## Back to numbers

```text
toNat c                          =  c Nat succ 0

toNat (ofNat n)                  =  n
toNat (add (ofNat m) (ofNat n))  =  m + n
toNat (mul (ofNat m) (ofNat n))  =  m * n
toNat (exp (ofNat m) (ofNat n))  =  m ^ n
```

The other direction, `ofNat (toNat c) = c`, is not there. It needs that `c` does the same thing for every `α`, which is parametricity. That is true of the terms one can write in System F, but it is something about them from the outside, and the file does not have it.

## Prop does not have this problem

`∀ R : Prop` stays in `Prop`. So the connectives are what they are good for, and nothing is too large.

```math
\begin{aligned}
\bot &\;\leftrightarrow\; \forall R.\; R \\
P \land Q &\;\leftrightarrow\; \forall R.\; (P \to Q \to R) \to R \\
P \lor Q &\;\leftrightarrow\; \forall R.\; (P \to R) \to (Q \to R) \to R \\
\exists x.\, P\, x &\;\leftrightarrow\; \forall R.\; (\forall x.\, P\, x \to R) \to R
\end{aligned}
```

From left to right, choose `R` to be the thing itself. It is `n Church` again, and here it is allowed.

## References

- J.-Y. Girard, Y. Lafont, P. Taylor, *Proofs and Types*, 1989, chapter 11.
- J. C. Reynolds, *Types, abstraction and parametric polymorphism*, 1983.

# de Bruijn

A bound variable is a pointer to its λ. The name was only there for us. The code is in [debruijn.ml](debruijn.ml).

## Syntax

```text
M, N ::= n | λ. M | M N

λx. x                      λ. 0
λx. λy. x                  λ. λ. 1
λf. λg. λx. f x (g x)      λ. λ. λ. 2 0 (1 0)
```

`n` counts how many λ there are between the variable and its own. So `M ≡α N` is just `M = N`.

## Shifting

A term that goes under a λ is now one step further from everything outside of it.

```text
↑ᵈ_c n        =  n + d            (n ≥ c)
↑ᵈ_c n        =  n                (n < c)
↑ᵈ_c (λ. M)   =  λ. ↑ᵈ_(c+1) M
↑ᵈ_c (M N)    =  (↑ᵈ_c M) (↑ᵈ_c N)
```

The cutoff `c` is how many variables are bound inside of the term, those do not move.

## Substitution

```text
n[k ≔ N]       =  n               (n < k)
n[k ≔ N]       =  ↑ᵏ_0 N          (n = k)
n[k ≔ N]       =  n - 1           (n > k)   // a λ is gone
(λ. M)[k ≔ N]  =  λ. M[k + 1 ≔ N]
(M L)[k ≔ N]   =  M[k ≔ N] L[k ≔ N]

(λ. M) N  |->  M[0 ≔ N]
```

No side condition about free variables, compare with [capture.md](capture.md). The bug did not go away for free though, forgetting a shift is the same mistake wearing numbers.

## References

- N. G. de Bruijn, *Lambda calculus notation with nameless dummies*, 1972.

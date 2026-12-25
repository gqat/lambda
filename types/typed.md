# Typed terms

A type checker says no to `true false`. Here nobody has to, because it cannot be written. The code is in [typed.hs](typed.hs).

```haskell
eval :: Env ctx -> Term ctx a -> a
```

## The rules are the constructors

A variable is not a number, it is a proof that the context has something at that position.

```math
\frac{}{\Gamma, A \ni 0 : A}
\qquad
\frac{\Gamma \ni n : A}{\Gamma, B \ni \mathsf{S}\, n : A}
```

A term is a typing derivation.

```math
\frac{\Gamma \ni n : A}{\Gamma \vdash n : A}
\qquad
\frac{\Gamma, A \vdash M : B}{\Gamma \vdash \lambda.\, M : A \to B}
\qquad
\frac{\Gamma \vdash M : A \to B \quad \Gamma \vdash N : A}{\Gamma \vdash M\; N : B}
```

```math
\frac{}{\Gamma \vdash \mathsf{true}, \mathsf{false} : \mathbb{B}}
\qquad
\frac{\Gamma \vdash M : \mathbb{B} \quad \Gamma \vdash N : A \quad \Gamma \vdash L : A}{\Gamma \vdash \mathsf{if}\; M\; \mathsf{then}\; N\; \mathsf{else}\; L : A}
```

## The types are the types

```math
[\![ \mathbb{B} ]\!] = \mathsf{Bool}
\qquad
[\![ A \to B ]\!] = [\![ A ]\!] \to [\![ B ]\!]
```

So a function is a function and a boolean is a boolean. There is no type of values with one constructor for each, no `Maybe`, and no error case in `eval`. An empty context has no variables, so looking one up in it is not a case either.

## Two ways to say no

```text
                 stlc.ml                      typed.hs
true false       expected arrow type          Bool is not Bool → b
λx. x x          no annotation makes it pass  a is not a → b
x                unbound variable x           Var '[] a is empty
```

In [stlc.ml](stlc.ml) the terms come first and the types judge them. Here there is nothing to judge. The price is that text from a file still needs a checker, somebody has to build the derivation.

Haskell itself has `undefined`, so all of this is true for the terms that are finished.

## References

- T. Altenkirch, B. Reus, *Monadic presentations of lambda terms using generalized inductive types*, 1999.
- H. Xi, C. Chen, G. Chen, *Guarded recursive datatype constructors*, 2003.

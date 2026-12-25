# Church encodings

Data can be represented by its own fold; how far that goes depends on whether the universe is predicative or impredicative. The Lean definitions and proofs are in [church.lean](church.lean).

## Numerals in predicative Type

A Church numeral takes a type `α`, a step `f : α → α`, and a start `x : α`, and iterates `f` `n` times:

```math
\mathrm{Church} \;=\; \forall \alpha : \mathrm{Type},\; (\alpha \to \alpha) \to \alpha \to \alpha
```

```text
zero     = λα f x. x
succ n   = λα f x. f (n α f x)
add  m n = λα f x. m α f (n α f x)
mul  m n = λα f x. m α (n α f) x
exp  m n = λα f x. n (α → α) (m α) f x
```

Exponentiation needs care with universes. In System F, type quantification is impredicative: `∀ α. (α → α) → α → α` is itself in the domain of `∀ α`, so `exp m n` can iterate `mul m` on `1` at type `Church` (`n Church (mul m) one`). In Lean, `Type` (`Type 0`) is predicative, so quantifying over `α : Type` places `Church` in `Type 1`, and `n Church` does not typecheck unless the exponent `n` is moved to a higher universe.

Instantiating `n` at `α → α` instead (`n (α → α) (m α)`) keeps `exp : Church → Church → Church` at one universe level: whenever `α : Type`, the function space `α → α` is still in `Type`. Here `m α : (α → α) → (α → α)` sends any `g` to its `m`-fold iterate, and applying that transformer `n` times sends `f` to its `m^n`-fold iterate.

## Conversions and parametricity

Evaluating a numeral at `Nat`, `Nat.succ`, and `0` decodes it back to `Nat`:

```math
\mathrm{toNat}\; c \;=\; c\; \mathrm{Nat}\; \mathrm{succ}\; 0
```

On numerals built by `ofNat : Nat → Church`, [church.lean](church.lean) proves:

```math
\begin{aligned}
\mathrm{toNat}\; (\mathrm{ofNat}\; n) &= n \\
\mathrm{toNat}\; (\mathrm{add}\; (\mathrm{ofNat}\; m)\; (\mathrm{ofNat}\; n)) &= m + n \\
\mathrm{toNat}\; (\mathrm{mul}\; (\mathrm{ofNat}\; m)\; (\mathrm{ofNat}\; n)) &= m \cdot n \\
\mathrm{toNat}\; (\mathrm{exp}\; (\mathrm{ofNat}\; m)\; (\mathrm{ofNat}\; n)) &= m^n
\end{aligned}
```

It does not claim the reverse equation `ofNat (toNat c) = c` for arbitrary `c : Church`. Proving that every polymorphic `c` acts uniformly across all types `α` with the same iteration count requires Reynolds's relational parametricity, which holds externally for closed System F terms but is not an internal theorem of Lean's type theory.

## Connectives in impredicative Prop

Unlike `Type`, Lean's `Prop` (`Sort 0`) is impredicative: quantifying over all `R : Prop` stays in `Prop`. Logical connectives can therefore be defined directly by their eliminators, and each is proved equivalent (`↔`) to Lean's inductive definition:

```math
\begin{aligned}
\bot &\;\leftrightarrow\; \forall R : \mathrm{Prop},\; R \\
P \land Q &\;\leftrightarrow\; \forall R : \mathrm{Prop},\; (P \to Q \to R) \to R \\
P \lor Q &\;\leftrightarrow\; \forall R : \mathrm{Prop},\; (P \to R) \to (Q \to R) \to R \\
(\exists x : \alpha,\; P\; x) &\;\leftrightarrow\; \forall R : \mathrm{Prop},\; (\forall x : \alpha,\; P\; x \to R) \to R
\end{aligned}
```

From right to left is each connective's elimination rule; from left to right instantiates `R` with the target proposition itself (`False`, `P ∧ Q`, `P ∨ Q`, `∃ x, P x`) and feeds its constructors, which only typechecks because the target proposition lives in the same universe `Prop` that `R` ranges over.

## References

- Jean-Yves Girard, Yves Lafont, and Paul Taylor, *Proofs and Types*, Cambridge University Press (1989), Chapter 11.
- John C. Reynolds, "Types, abstraction and parametric polymorphism", *Information Processing 83*, North-Holland (1983), pp. 513–523.

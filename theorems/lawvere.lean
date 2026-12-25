/-
  Lawvere's fixed point theorem (1969).

    (∃ e : A ↠ (A → B))  ⟹  ∀ f : B → B, ∃ b : B, f b = b

  One diagonal λx. f (e x x) gives fixed points when e is surjective,
  and rules out surjections whenever B has a map without a fixed point.
-/

/-- `∀ y, ∃ x, e x = y` -/
def Surjective {A : Sort u} {B : Sort v} (e : A → B) : Prop :=
  ∀ y, ∃ x, e x = y

/-- `diag e f = λx. f (e x x)` -/
def diag {A : Sort u} {B : Sort v} (e : A → (A → B)) (f : B → B) : A → B :=
  fun x => f (e x x)

/-- If `e : A → (A → B)` is surjective, every `f : B → B` has a fixed point `f b = b`. -/
theorem lawvere {A : Sort u} {B : Sort v} (e : A → (A → B))
    (he : Surjective e) (f : B → B) : ∃ b : B, f b = b :=
  let ⟨a, ha⟩ := he (diag e f)
  ⟨e a a, (congrFun ha a).symm⟩

/-- Contrapositive: if `f : B → B` has no fixed point, no `e : A → (A → B)` is surjective. -/
theorem no_surjection {A : Sort u} {B : Sort v}
    (f : B → B) (hf : ∀ b, f b ≠ b) : ¬ ∃ e : A → (A → B), Surjective e :=
  fun ⟨e, he⟩ =>
    let ⟨b, hb⟩ := lawvere e he f
    hf b hb

/-- `(¬ P) ≠ P` -/
theorem not_ne_self (P : Prop) : (¬ P) ≠ P := fun h =>
  have hnp : ¬ P := fun hp => h.mpr hp hp
  hnp (h.mp hnp)

/-- `not b ≠ b` -/
theorem bool_not_ne_self : ∀ b : Bool, not b ≠ b
  | true, h => nomatch h
  | false, h => nomatch h

/-- `n + 1 ≠ n` -/
theorem succ_ne_self : ∀ n : Nat, n + 1 ≠ n
  | 0, h => nomatch h
  | n + 1, h => succ_ne_self n (Nat.succ.inj h)

/-- Cantor's theorem: no surjection `A → (A → Prop)`. -/
theorem cantor {A : Sort u} : ¬ ∃ e : A → (A → Prop), Surjective e :=
  no_surjection Not not_ne_self

/-- Uncountability of `Nat → Bool`: no surjection `Nat → (Nat → Bool)`. -/
theorem no_surjection_nat_bool : ¬ ∃ e : Nat → (Nat → Bool), Surjective e :=
  no_surjection not bool_not_ne_self

/-- Uncountability of `Nat → Nat`: no surjection `Nat → (Nat → Nat)`. -/
theorem no_surjection_nat_nat : ¬ ∃ e : Nat → (Nat → Nat), Surjective e :=
  no_surjection (· + 1) succ_ne_self

/-! Examples: `diag` builds a function that disagrees with every row `e n` at `n`. -/

example : diag (fun (m n : Nat) => m == n) not 0 = false := rfl
example : diag (fun (m n : Nat) => m + n) (· + 1) 3 = 7 := rfl

#guard (List.range 10).all fun n =>
  let e := fun (m k : Nat) => (m + 2 * k) % 3 == 0
  diag e not n != e n n

#guard (List.range 10).all fun n =>
  let e := fun (m k : Nat) => m + k
  diag e (· + 1) n != e n n

#print axioms lawvere
#print axioms cantor
#print axioms no_surjection_nat_bool
#print axioms no_surjection_nat_nat

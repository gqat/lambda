/-
  Church encodings in Lean's predicative Type and impredicative Prop.

    Church = ∀ α : Type, (α → α) → α → α

  In Type, Church itself lives in Type 1, so numerals cannot instantiate α
  with Church; exp still stays in Church by instantiating α with α → α.
  In Prop, ∀ R : Prop, ... stays in Prop, so ∧, ∨, ∃ and False are definable
  directly by their eliminators.
-/

/-- `∀ α : Type, (α → α) → α → α` -/
def Church : Type 1 := ∀ α : Type, (α → α) → α → α

namespace Church

/-- `0 = λf x. x` -/
def zero : Church := fun _ _ x => x

/-- `succ n = λf x. f (n f x)` -/
def succ (n : Church) : Church := fun α f x => f (n α f x)

/-- `add m n = λf x. m f (n f x)` -/
def add (m n : Church) : Church := fun α f x => m α f (n α f x)

/-- `mul m n = λf x. m (n f) x` -/
def mul (m n : Church) : Church := fun α f x => m α (n α f) x

/-- `exp m n = λf x. n (α → α) (m α) f x` -/
def exp (m n : Church) : Church := fun α f x => n (α → α) (m α) f x

/-- `ofNat n = λf x. fⁿ x` -/
def ofNat : Nat → Church
  | 0 => zero
  | n + 1 => succ (ofNat n)

/-- `toNat c = c Nat succ 0` -/
def toNat (c : Church) : Nat := c Nat Nat.succ 0

/-- `ofNat m α f (f x) = f (ofNat m α f x)` -/
theorem ofNat_step (m : Nat) (α : Type) (f : α → α) (x : α) :
    ofNat m α f (f x) = f (ofNat m α f x) := by
  induction m with
  | zero => rfl
  | succ _ ih => exact congrArg f ih

/-- `add (ofNat m) (ofNat n) α f x = ofNat (m + n) α f x` -/
theorem ofNat_add (m n : Nat) (α : Type) (f : α → α) (x : α) :
    add (ofNat m) (ofNat n) α f x = ofNat (m + n) α f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (ofNat_step m α f (ofNat n α f x)).trans (congrArg f ih)

/-- `mul (ofNat m) (ofNat n) α f x = ofNat (m * n) α f x` -/
theorem ofNat_mul : ∀ (m n : Nat) (α : Type) (f : α → α) (x : α),
    mul (ofNat m) (ofNat n) α f x = ofNat (m * n) α f x
  | 0, n, α, f, x =>
    congrArg (fun k => ofNat k α f x) (Nat.zero_mul n).symm
  | m + 1, n, α, f, x =>
    calc
      mul (ofNat (m + 1)) (ofNat n) α f x
      _ = ofNat n α f (ofNat m α (ofNat n α f) x) := rfl
      _ = ofNat m α (ofNat n α f) (ofNat n α f x) := (ofNat_step m α (ofNat n α f) x).symm
      _ = ofNat (m * n) α f (ofNat n α f x) := ofNat_mul m n α f (ofNat n α f x)
      _ = ofNat (m * n + n) α f x := ofNat_add (m * n) n α f x
      _ = ofNat ((m + 1) * n) α f x :=
          congrArg (fun k => ofNat k α f x) (Nat.succ_mul m n).symm

/-- `exp (ofNat m) (ofNat n) α f x = ofNat (m ^ n) α f x` -/
theorem ofNat_exp : ∀ (m n : Nat) (α : Type) (f : α → α) (x : α),
    exp (ofNat m) (ofNat n) α f x = ofNat (m ^ n) α f x
  | _, 0, _, _, _ => rfl
  | m, n + 1, α, f, x =>
    calc
      exp (ofNat m) (ofNat (n + 1)) α f x
      _ = ofNat m α (ofNat n (α → α) (ofNat m α) f) x := rfl
      _ = ofNat n (α → α) (ofNat m α) (ofNat m α f) x :=
          congrFun (ofNat_step n (α → α) (ofNat m α) f).symm x
      _ = ofNat (m ^ n) α (ofNat m α f) x :=
          ofNat_exp m n α (ofNat m α f) x
      _ = ofNat (m ^ n * m) α f x :=
          ofNat_mul (m ^ n) m α f x
      _ = ofNat (m ^ (n + 1)) α f x := rfl

/-- `toNat zero = 0` -/
theorem toNat_zero : toNat zero = 0 := rfl

/-- `toNat (succ c) = toNat c + 1` -/
theorem toNat_succ (c : Church) : toNat (succ c) = toNat c + 1 := rfl

/-- `toNat (ofNat n) = n` -/
theorem toNat_ofNat : ∀ n : Nat, toNat (ofNat n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (toNat_ofNat n)

/-- `toNat (add (ofNat m) (ofNat n)) = m + n` -/
theorem toNat_add (m n : Nat) : toNat (add (ofNat m) (ofNat n)) = m + n :=
  (ofNat_add m n Nat Nat.succ 0).trans (toNat_ofNat (m + n))

/-- `toNat (mul (ofNat m) (ofNat n)) = m * n` -/
theorem toNat_mul (m n : Nat) : toNat (mul (ofNat m) (ofNat n)) = m * n :=
  (ofNat_mul m n Nat Nat.succ 0).trans (toNat_ofNat (m * n))

/-- `toNat (exp (ofNat m) (ofNat n)) = m ^ n` -/
theorem toNat_exp (m n : Nat) : toNat (exp (ofNat m) (ofNat n)) = m ^ n :=
  (ofNat_exp m n Nat Nat.succ 0).trans (toNat_ofNat (m ^ n))

end Church

/-! Impredicative encodings in `Prop`: quantifying over `R : Prop` stays in `Prop`. -/

/-- `⊥ ≡ ∀ R : Prop, R` -/
def CFalse : Prop := ∀ R : Prop, R

/-- `P ∧ Q ≡ ∀ R : Prop, (P → Q → R) → R` -/
def CAnd (P Q : Prop) : Prop := ∀ R : Prop, (P → Q → R) → R

/-- `P ∨ Q ≡ ∀ R : Prop, (P → R) → (Q → R) → R` -/
def COr (P Q : Prop) : Prop := ∀ R : Prop, (P → R) → (Q → R) → R

/-- `(∃ x : α, P x) ≡ ∀ R : Prop, (∀ x : α, P x → R) → R` -/
def CExists {α : Sort u} (P : α → Prop) : Prop :=
  ∀ R : Prop, (∀ x : α, P x → R) → R

/-- `CFalse ↔ False` -/
theorem cFalse_iff : CFalse ↔ False :=
  ⟨fun h => h False, fun hf _ => hf.elim⟩

/-- `CAnd P Q ↔ P ∧ Q` -/
theorem cAnd_iff (P Q : Prop) : CAnd P Q ↔ P ∧ Q :=
  ⟨fun h => h (P ∧ Q) And.intro, fun ⟨p, q⟩ _ k => k p q⟩

/-- `COr P Q ↔ P ∨ Q` -/
theorem cOr_iff (P Q : Prop) : COr P Q ↔ P ∨ Q :=
  ⟨fun h => h (P ∨ Q) Or.inl Or.inr,
   fun
   | .inl p, _, kp, _ => kp p
   | .inr q, _, _, kq => kq q⟩

/-- `CExists P ↔ ∃ x, P x` -/
theorem cExists_iff {α : Sort u} (P : α → Prop) : CExists P ↔ ∃ x, P x :=
  ⟨fun h => h (∃ x, P x) Exists.intro, fun ⟨x, px⟩ _ k => k x px⟩

/-! Executable checks -/

example : Church.toNat (Church.add (Church.ofNat 3) (Church.ofNat 4)) = 7 := rfl
example : Church.toNat (Church.mul (Church.ofNat 6) (Church.ofNat 7)) = 42 := rfl
example : Church.toNat (Church.exp (Church.ofNat 2) (Church.ofNat 5)) = 32 := rfl
example : Church.toNat (Church.exp (Church.ofNat 0) (Church.ofNat 0)) = 1 := rfl

#guard Church.toNat (Church.exp (Church.ofNat 2) (Church.ofNat 10)) == 1024
#guard Church.toNat (Church.exp (Church.ofNat 3) (Church.ofNat 5)) == 243

#print axioms Church.toNat_ofNat
#print axioms Church.toNat_add
#print axioms Church.toNat_mul
#print axioms Church.toNat_exp
#print axioms cFalse_iff
#print axioms cAnd_iff
#print axioms cOr_iff
#print axioms cExists_iff

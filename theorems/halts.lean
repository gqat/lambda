/-
  Every well-typed program halts.

  Simply typed λ-calculus with booleans and a call-by-value evaluator.
  Variables are de Bruijn indices and functions are closures,
  so there is no substitution anywhere, and no substitution lemma.

  Induction on the typing alone is not enough, because the body of a function
  runs with an argument that is not a subterm. The way out is a logical relation,
  `Good A v`, which for functions says: good arguments give good results.
-/

inductive Ty where
  /-- 𝔹 -/
  | bool
  /-- A → B -/
  | arrow (A B : Ty)

inductive Term where
  /-- n -/
  | var (n : Nat)
  /-- λ. M -/
  | lam (M : Term)
  /-- M N -/
  | app (M N : Term)
  | true
  | false
  /-- if M then N else K -/
  | ite (M N K : Term)

inductive Value where
  | true
  | false
  /-- ⟨ρ, λ. M⟩ -/
  | closure (ρ : List Value) (M : Term)

/-- Γ ⊢ M : A -/
inductive HasType : List Ty → Term → Ty → Prop where
  | var : Γ[n]? = some A → HasType Γ (.var n) A
  | lam : HasType (A :: Γ) M B → HasType Γ (.lam M) (.arrow A B)
  | app : HasType Γ M (.arrow A B) → HasType Γ N A → HasType Γ (.app M N) B
  | true : HasType Γ .true .bool
  | false : HasType Γ .false .bool
  | ite : HasType Γ M .bool → HasType Γ N A → HasType Γ K A →
      HasType Γ (.ite M N K) A

/-- ρ ⊢ M ⇓ v -/
inductive Eval : List Value → Term → Value → Prop where
  | var : ρ[n]? = some v → Eval ρ (.var n) v
  | lam : Eval ρ (.lam M) (.closure ρ M)
  | app : Eval ρ M (.closure ρ' K) → Eval ρ N v → Eval (v :: ρ') K w →
      Eval ρ (.app M N) w
  | true : Eval ρ .true .true
  | false : Eval ρ .false .false
  | ite_true : Eval ρ M .true → Eval ρ N v → Eval ρ (.ite M N K) v
  | ite_false : Eval ρ M .false → Eval ρ K v → Eval ρ (.ite M N K) v

/-- v ∈ ⟦A⟧, by recursion on the type. -/
def Good : Ty → Value → Prop
  | .bool, v => v = .true ∨ v = .false
  | .arrow A B, v => ∃ ρ M, v = .closure ρ M ∧
      ∀ a, Good A a → ∃ b, Eval (a :: ρ) M b ∧ Good B b

/-- ρ ∈ ⟦Γ⟧ -/
def GoodEnv (Γ : List Ty) (ρ : List Value) : Prop :=
  ∀ (n : Nat) (A : Ty), Γ[n]? = some A → ∃ v, ρ[n]? = some v ∧ Good A v

theorem GoodEnv.nil : GoodEnv [] [] := by
  intro n A h
  simp at h

theorem GoodEnv.cons (hv : Good A v) (hρ : GoodEnv Γ ρ) :
    GoodEnv (A :: Γ) (v :: ρ) := by
  intro n B h
  cases n with
  | zero =>
    simp at h
    subst h
    exact ⟨v, by simp, hv⟩
  | succ n =>
    simp at h
    simpa using hρ n B h

/-- Γ ⊢ M : A and ρ ∈ ⟦Γ⟧ imply ρ ⊢ M ⇓ v for some v ∈ ⟦A⟧. -/
theorem fundamental (h : HasType Γ M A) :
    ∀ {ρ}, GoodEnv Γ ρ → ∃ v, Eval ρ M v ∧ Good A v := by
  induction h with
  | var h =>
    intro ρ hρ
    let ⟨v, hv, good⟩ := hρ _ _ h
    exact ⟨v, .var hv, good⟩
  | lam _ ih =>
    intro ρ hρ
    exact ⟨_, .lam, ρ, _, rfl, fun a ha => ih (hρ.cons ha)⟩
  | app _ _ ihM ihN =>
    intro ρ hρ
    let ⟨_, evalM, ρ', K, eq, good⟩ := ihM hρ
    let ⟨a, evalN, ha⟩ := ihN hρ
    let ⟨b, evalK, hb⟩ := good a ha
    subst eq
    exact ⟨b, .app evalM evalN evalK, hb⟩
  | true => exact fun _ => ⟨_, .true, .inl rfl⟩
  | false => exact fun _ => ⟨_, .false, .inr rfl⟩
  | ite _ _ _ ihM ihN ihK =>
    intro ρ hρ
    let ⟨_, evalM, good⟩ := ihM hρ
    cases good with
    | inl eq =>
      subst eq
      let ⟨v, evalN, hv⟩ := ihN hρ
      exact ⟨v, .ite_true evalM evalN, hv⟩
    | inr eq =>
      subst eq
      let ⟨v, evalK, hv⟩ := ihK hρ
      exact ⟨v, .ite_false evalM evalK, hv⟩

/-- ∅ ⊢ M : A implies ∅ ⊢ M ⇓ v. -/
theorem halts (h : HasType [] M A) : ∃ v, Eval [] M v :=
  let ⟨v, eval, _⟩ := fundamental h GoodEnv.nil
  ⟨v, eval⟩

/-- A closed boolean really is a boolean. -/
theorem canonicity (h : HasType [] M .bool) :
    Eval [] M .true ∨ Eval [] M .false := by
  let ⟨v, eval, good⟩ := fundamental h GoodEnv.nil
  cases good with
  | inl eq => exact .inl (eq ▸ eval)
  | inr eq => exact .inr (eq ▸ eval)

/-! The types are doing the work, without them there is Ω. -/

/-- ω = λx. x x -/
def ω : Term := .lam (.app (.var 0) (.var 0))

/-- Ω = ω ω -/
def Ω : Term := .app ω ω

/-- Ω has no value. -/
theorem Ω_diverges : ¬ ∃ v, Eval [] Ω v := by
  -- the body of ω, running with ω as the argument, needs itself to finish
  have loop : ∀ {ρ M v}, Eval ρ M v →
      M = .app (.var 0) (.var 0) →
      (∃ ρ₀ ρ₁, ρ = .closure ρ₀ (.app (.var 0) (.var 0)) :: ρ₁) → False := by
    intro ρ M v h
    induction h with
    | app hM hN _ _ _ ih =>
      intro eq ⟨ρ₀, ρ₁, eqρ⟩
      cases eq
      subst eqρ
      cases hM with
      | var hM =>
        cases hN with
        | var hN =>
          simp at hM hN
          obtain ⟨rfl, rfl⟩ := hM
          subst hN
          exact ih rfl ⟨_, _, rfl⟩
    | _ => intro eq; cases eq
  intro ⟨v, h⟩
  cases h with
  | app hM hN hK =>
    cases hM
    cases hN
    exact loop hK rfl ⟨_, _, rfl⟩

/-- So it cannot have a type. -/
theorem Ω_untypable : ¬ ∃ A, HasType [] Ω A :=
  fun ⟨_, h⟩ => Ω_diverges (halts h)

#print axioms halts
#print axioms Ω_untypable

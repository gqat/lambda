/-
  The Church–Rosser theorem for the untyped λ-calculus.

    M ⟶* N₁  ∧  M ⟶* N₂   ⟹   ∃ K, N₁ ⟶* K  ∧  N₂ ⟶* K

  Variables are de Bruijn indices, with parallel renamings and substitutions.
  One-step β-reduction fails the diamond property because a redex can be copied
  before it is contracted. Parallel reduction (⇛) contracts any number of
  existing redexes at once and satisfies Takahashi's triangle property:
  every parallel reduct of M reduces in one parallel step to M*, its complete
  development.
-/

/-- Untyped λ-terms with de Bruijn indices. -/
inductive Term where
  /-- n -/
  | var (n : Nat)
  /-- λ. M -/
  | lam (M : Term)
  /-- M N -/
  | app (M N : Term)

namespace Term

private theorem congr_app {M₁ M₂ N₁ N₂ : Term} (hM : M₁ = M₂) (hN : N₁ = N₂) :
    app M₁ N₁ = app M₂ N₂ :=
  hM ▸ hN ▸ rfl

/-- Lift a renaming under one λ-binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Apply a renaming `ρ : Nat → Nat` to every free variable of a term. -/
def ren (ρ : Nat → Nat) : Term → Term
  | .var n => .var (ρ n)
  | .lam M => .lam (M.ren (liftRen ρ))
  | .app M N => .app (M.ren ρ) (N.ren ρ)

/-- Lift a substitution under one λ-binder. -/
def liftSubst (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n + 1 => (σ n).ren Nat.succ

/-- Apply a parallel substitution `σ : Nat → Term` to every free variable of a term. -/
def subst (σ : Nat → Term) : Term → Term
  | .var n => σ n
  | .lam M => .lam (M.subst (liftSubst σ))
  | .app M N => .app (M.subst σ) (N.subst σ)

/-- Prepend a term to a substitution: `0 ↦ N`, `n + 1 ↦ σ n`. -/
def cons (N : Term) (σ : Nat → Term) : Nat → Term
  | 0 => N
  | n + 1 => σ n

/-- Single substitution `M[0 ≔ N]`. -/
def subst0 (M N : Term) : Term :=
  M.subst (cons N .var)

/-- Pointwise equal renamings act the same on terms. -/
theorem ren_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ M : Term, M.ren ρ₁ = M.ren ρ₂
  | .var n => congrArg var (h n)
  | .lam M => congrArg lam <|
      ren_ext (by intro n; cases n with | zero => rfl | succ n => exact congrArg (· + 1) (h n)) M
  | .app M N => congr_app (ren_ext h M) (ren_ext h N)

/-- Composition of two renamings. -/
theorem ren_ren (ρ₁ ρ₂ : Nat → Nat) :
    ∀ M : Term, (M.ren ρ₁).ren ρ₂ = M.ren (fun n => ρ₂ (ρ₁ n))
  | .var _ => rfl
  | .lam M => congrArg lam <|
      (ren_ren (liftRen ρ₁) (liftRen ρ₂) M).trans <|
        ren_ext (by intro n; cases n <;> rfl) M
  | .app M N => congr_app (ren_ren ρ₁ ρ₂ M) (ren_ren ρ₁ ρ₂ N)

/-- Pointwise equal substitutions act the same on terms. -/
theorem subst_ext {σ₁ σ₂ : Nat → Term} (h : ∀ n, σ₁ n = σ₂ n) :
    ∀ M : Term, M.subst σ₁ = M.subst σ₂
  | .var n => h n
  | .lam M => congrArg lam <|
      subst_ext (by intro n; cases n with | zero => rfl | succ n => exact congrArg (ren Nat.succ) (h n)) M
  | .app M N => congr_app (subst_ext h M) (subst_ext h N)

/-- The identity substitution leaves a term unchanged. -/
theorem subst_var : ∀ M : Term, M.subst var = M
  | .var _ => rfl
  | .lam M => congrArg lam <|
      (subst_ext (by intro n; cases n <;> rfl) M).trans (subst_var M)
  | .app M N => congr_app (subst_var M) (subst_var N)

/-- Renaming followed by substitution is a single substitution. -/
theorem subst_ren (ρ : Nat → Nat) (σ : Nat → Term) :
    ∀ M : Term, (M.ren ρ).subst σ = M.subst (fun n => σ (ρ n))
  | .var _ => rfl
  | .lam M => congrArg lam <|
      (subst_ren (liftRen ρ) (liftSubst σ) M).trans <|
        subst_ext (by intro n; cases n <;> rfl) M
  | .app M N => congr_app (subst_ren ρ σ M) (subst_ren ρ σ N)

/-- Substitution followed by renaming is a single substitution. -/
theorem ren_subst (σ : Nat → Term) (ρ : Nat → Nat) :
    ∀ M : Term, (M.subst σ).ren ρ = M.subst (fun n => (σ n).ren ρ)
  | .var _ => rfl
  | .lam M => congrArg lam <|
      (ren_subst (liftSubst σ) (liftRen ρ) M).trans <|
        subst_ext (by
          intro n; cases n with
          | zero => rfl
          | succ n => exact (ren_ren Nat.succ (liftRen ρ) (σ n)).trans (ren_ren ρ Nat.succ (σ n)).symm) M
  | .app M N => congr_app (ren_subst σ ρ M) (ren_subst σ ρ N)

/-- Composition of two parallel substitutions. -/
theorem subst_subst (σ τ : Nat → Term) :
    ∀ M : Term, (M.subst σ).subst τ = M.subst (fun n => (σ n).subst τ)
  | .var _ => rfl
  | .lam M => congrArg lam <|
      (subst_subst (liftSubst σ) (liftSubst τ) M).trans <|
        subst_ext (by
          intro n; cases n with
          | zero => rfl
          | succ n => exact (subst_ren Nat.succ (liftSubst τ) (σ n)).trans (ren_subst τ Nat.succ (σ n)).symm) M
  | .app M N => congr_app (subst_subst σ τ M) (subst_subst σ τ N)

/-- Renaming commutes with single substitution `M[0 ≔ N]`. -/
theorem ren_subst0 (ρ : Nat → Nat) (M N : Term) :
    (M.subst0 N).ren ρ = (M.ren (liftRen ρ)).subst0 (N.ren ρ) := by
  unfold subst0
  rw [ren_subst, subst_ren]
  refine subst_ext (fun n => ?_) M
  cases n <;> rfl

/-- Parallel substitution commutes with single substitution `M[0 ≔ N]`. -/
theorem subst_subst0 (σ : Nat → Term) (M N : Term) :
    (M.subst0 N).subst σ = (M.subst (liftSubst σ)).subst0 (N.subst σ) := by
  unfold subst0
  rw [subst_subst, subst_subst]
  refine subst_ext (fun n => ?_) M
  cases n with
  | zero => rfl
  | succ n =>
    show σ n = ((σ n).ren Nat.succ).subst (cons (N.subst σ) var)
    rw [subst_ren]
    exact (subst_var (σ n)).symm

/-- Takahashi's complete development `M*`, contracting every β-redex present in `M`. -/
def dev : Term → Term
  | .var n => .var n
  | .lam M => .lam M.dev
  | .app (.var n) N => .app (.var n) N.dev
  | .app (.lam M) N => M.dev.subst0 N.dev
  | .app (.app A B) N => .app (app A B).dev N.dev

end Term

/-- Reflexive transitive closure `R*` of a relation `R`. -/
inductive Star (R : α → α → Prop) : α → α → Prop where
  | refl : Star R a a
  | head : R a b → Star R b c → Star R a c

/-- A single `R`-step is a `Star R`-path. -/
theorem Star.single {R : α → α → Prop} (h : R a b) : Star R a b :=
  .head h .refl

/-- Transitivity of `Star R`. -/
theorem Star.trans {R : α → α → Prop} (h₁ : Star R a b) (h₂ : Star R b c) : Star R a c := by
  induction h₁ with
  | refl => exact h₂
  | head h _ ih => exact .head h (ih h₂)

/-- Map a function across `Star` when it preserves steps. -/
theorem Star.map {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ {x y}, R x y → S (f x) (f y)) (h : Star R a b) : Star S (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | head h _ ih => exact .head (hf h) ih

/-- Lift a relation inclusion `R ⊆ S` to `Star R ⊆ Star S`. -/
theorem Star.mono {R S : α → α → Prop} (f : ∀ {x y}, R x y → S x y) (h : Star R a b) :
    Star S a b :=
  h.map id f

/-- Lift `R ⊆ Star S` to `Star R ⊆ Star S`. -/
theorem Star.lift {R S : α → α → Prop} (f : ∀ {x y}, R x y → Star S x y) (h : Star R a b) :
    Star S a b := by
  induction h with
  | refl => exact .refl
  | head h _ ih => exact (f h).trans ih

/-- A relation has the diamond property when any one-step fork closes in one step. -/
def Diamond (R : α → α → Prop) : Prop :=
  ∀ {a b c}, R a b → R a c → ∃ d, R b d ∧ R c d

/-- Strip lemma: one `R`-step against a `Star R`-path when `R` has the diamond property. -/
theorem diamond_strip {R : α → α → Prop} (hD : Diamond R)
    (h₁ : R a b) (h₂ : Star R a c) : ∃ d, Star R b d ∧ R c d := by
  induction h₂ generalizing b with
  | refl => exact ⟨b, .refl, h₁⟩
  | head hac _ ih =>
    let ⟨e, hbe, hce⟩ := hD h₁ hac
    let ⟨d, hed, hfd⟩ := ih hce
    exact ⟨d, .head hbe hed, hfd⟩

/-- If `R` has the diamond property, then `Star R` has the diamond property. -/
theorem diamond_star {R : α → α → Prop} (hD : Diamond R) : Diamond (Star R) := by
  intro a b c h₁ h₂
  induction h₁ generalizing c with
  | refl => exact ⟨c, h₂, .refl⟩
  | head hab _ ih =>
    let ⟨e, hbe, hce⟩ := diamond_strip hD hab h₂
    let ⟨d, hbd, hed⟩ := ih hbe
    exact ⟨d, hbd, .head hce hed⟩

/-- Ordinary one-step full β-reduction `M ⟶ N`. -/
inductive Step : Term → Term → Prop where
  | beta : Step (.app (.lam M) N) (M.subst0 N)
  | lam : Step M M' → Step (.lam M) (.lam M')
  | app_left : Step M M' → Step (.app M N) (.app M' N)
  | app_right : Step N N' → Step (.app M N) (.app M N')

/-- Multi-step β-reduction `M ⟶* N`, the reflexive transitive closure of `Step`. -/
abbrev Steps : Term → Term → Prop := Star Step

local infix:50 " ⟶ " => Step
local infix:50 " ⟶* " => Steps

/-- Congruence of `⟶*` under λ. -/
theorem Steps.lam (h : M ⟶* M') : Term.lam M ⟶* Term.lam M' :=
  h.map Term.lam Step.lam

/-- Congruence of `⟶*` in application. -/
theorem Steps.app (hM : M ⟶* M') (hN : N ⟶* N') : Term.app M N ⟶* Term.app M' N' :=
  (hM.map (Term.app · N) Step.app_left).trans (hN.map (Term.app M' ·) Step.app_right)

/-- Parallel β-reduction `M ⇛ N`. -/
inductive Par : Term → Term → Prop where
  | var : Par (.var n) (.var n)
  | lam : Par M M' → Par (.lam M) (.lam M')
  | app : Par M M' → Par N N' → Par (.app M N) (.app M' N')
  | beta : Par M M' → Par N N' → Par (.app (.lam M) N) (M'.subst0 N')

local infix:50 " ⇛ " => Par

/-- Parallel reduction is reflexive. -/
theorem par_refl : ∀ M : Term, M ⇛ M
  | .var _ => .var
  | .lam M => .lam (par_refl M)
  | .app M N => .app (par_refl M) (par_refl N)

/-- Renaming preserves parallel reduction. -/
theorem par_ren (ρ : Nat → Nat) (h : M ⇛ M') : M.ren ρ ⇛ M'.ren ρ := by
  induction h generalizing ρ with
  | var => exact .var
  | lam _ ih => exact .lam (ih (Term.liftRen ρ))
  | app _ _ ihM ihN => exact .app (ihM ρ) (ihN ρ)
  | beta _ _ ihM ihN =>
    rw [Term.ren_subst0]
    exact .beta (ihM (Term.liftRen ρ)) (ihN ρ)

/-- Parallel substitution preserves parallel reduction. -/
theorem par_subst {σ σ' : Nat → Term} (h : M ⇛ M') (hσ : ∀ n, σ n ⇛ σ' n) :
    M.subst σ ⇛ M'.subst σ' := by
  induction h generalizing σ σ' with
  | var => exact hσ _
  | lam _ ih =>
    exact .lam (ih fun | 0 => .var | n + 1 => par_ren Nat.succ (hσ n))
  | app _ _ ihM ihN => exact .app (ihM hσ) (ihN hσ)
  | beta _ _ ihM ihN =>
    rw [Term.subst_subst0]
    exact .beta (ihM fun | 0 => .var | n + 1 => par_ren Nat.succ (hσ n)) (ihN hσ)

/-- Single substitution preserves parallel reduction. -/
theorem par_subst0 (hM : M ⇛ M') (hN : N ⇛ N') : M.subst0 N ⇛ M'.subst0 N' :=
  par_subst hM fun | 0 => hN | _ + 1 => .var

/-- Takahashi's triangle property: every `M ⇛ N` continues to `N ⇛ M*`. -/
theorem triangle (h : M ⇛ N) : N ⇛ M.dev := by
  induction h with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | beta _ _ ihM ihN => exact par_subst0 ihM ihN
  | app hM _ ihM ihN =>
    cases hM with
    | lam _ =>
      cases ihM with
      | lam ihK => exact .beta ihK ihN
    | var => exact .app ihM ihN
    | app _ _ => exact .app ihM ihN
    | beta _ _ => exact .app ihM ihN

/-- Parallel reduction satisfies the diamond property. -/
theorem par_diamond : Diamond Par :=
  fun h₁ h₂ => ⟨_, triangle h₁, triangle h₂⟩

/-- Every one-step β-reduction is a parallel reduction. -/
theorem step_to_par (h : M ⟶ N) : M ⇛ N := by
  induction h with
  | beta => exact .beta (par_refl _) (par_refl _)
  | lam _ ih => exact .lam ih
  | app_left _ ih => exact .app ih (par_refl _)
  | app_right _ ih => exact .app (par_refl _) ih

/-- Every parallel reduction is a multi-step β-reduction. -/
theorem par_to_steps (h : M ⇛ N) : M ⟶* N := by
  induction h with
  | var => exact .refl
  | lam _ ih => exact ih.lam
  | app _ _ ihM ihN => exact ihM.app ihN
  | beta _ _ ihM ihN => exact (ihM.lam.app ihN).trans (.single .beta)

/-- Church–Rosser theorem: multi-step β-reduction is confluent. -/
theorem church_rosser (h₁ : M ⟶* N₁) (h₂ : M ⟶* N₂) :
    ∃ K, (N₁ ⟶* K) ∧ (N₂ ⟶* K) :=
  let ⟨K, k₁, k₂⟩ := diamond_star par_diamond (h₁.mono step_to_par) (h₂.mono step_to_par)
  ⟨K, k₁.lift par_to_steps, k₂.lift par_to_steps⟩

/-- A term is in normal form when no β-step applies to it. -/
def NormalForm (M : Term) : Prop :=
  ∀ N, ¬ (M ⟶ N)

/-- A normal form reduces only to itself. -/
theorem normalForm_steps (nf : NormalForm M) (h : M ⟶* N) : M = N := by
  cases h with
  | refl => rfl
  | head hstep _ => exact False.elim (nf _ hstep)

/-- Corollary: normal forms are unique. -/
theorem normalForm_unique (h₁ : M ⟶* N₁) (h₂ : M ⟶* N₂)
    (nf₁ : NormalForm N₁) (nf₂ : NormalForm N₂) : N₁ = N₂ :=
  let ⟨_, k₁, k₂⟩ := church_rosser h₁ h₂
  (normalForm_steps nf₁ k₁).trans (normalForm_steps nf₂ k₂).symm

/-! Concrete example: `M = (λx. x x) ((λy. y) z)` breaks one-step diamond,
    while `M* = z z` closes the fork in one parallel step. -/

/-- `I = λx. x` -/
def I : Term := .lam (.var 0)

/-- `ω = λx. x x` -/
def ω : Term := .lam (.app (.var 0) (.var 0))

/-- `M = (λx. x x) ((λy. y) 0)` -/
def exTerm : Term := .app ω (.app I (.var 0))

/-- Contracting the outer redex duplicates `(λy. y) 0`. -/
def exOuter : Term := .app (.app I (.var 0)) (.app I (.var 0))

/-- Contracting the inner redex gives `(λx. x x) 0`. -/
def exInner : Term := .app ω (.var 0)

/-- The common normal form `0 0`. -/
def exNF : Term := .app (.var 0) (.var 0)

/-- Complete development reaches `0 0` directly. -/
example : exTerm.dev = exNF := rfl

/-- Outer branch joins `0 0` in two β-steps, or one parallel step. -/
example : exOuter ⟶* exNF := .head (.app_left .beta) (.single (.app_right .beta))
example : exOuter ⇛ exNF := .app (.beta .var .var) (.beta .var .var)

/-- Inner branch joins `0 0` in one β-step, or one parallel step. -/
example : exInner ⟶* exNF := .single .beta
example : exInner ⇛ exNF := .beta (.app .var .var) .var

/-- `0 0` is in normal form. -/
theorem exNF_normal : NormalForm exNF := by
  intro N h
  cases h with
  | app_left h => cases h
  | app_right h => cases h

/-- One-step β-reduction fails even the reflexive diamond property. -/
theorem step_not_diamond :
    ¬ ∀ M N₁ N₂, (M ⟶ N₁) → (M ⟶ N₂) →
      ∃ K, (N₁ = K ∨ (N₁ ⟶ K)) ∧ (N₂ = K ∨ (N₂ ⟶ K)) := by
  intro hD
  have h₁ : exTerm ⟶ exOuter := .beta
  have h₂ : exTerm ⟶ exInner := .app_right .beta
  let ⟨K, hk₁, hk₂⟩ := hD exTerm exOuter exInner h₁ h₂
  have hK₂ : K = exInner ∨ K = exNF := by
    cases hk₂ with
    | inl eq => exact .inl eq.symm
    | inr h =>
      cases h with
      | beta => exact .inr rfl
      | app_left h =>
        cases h with
        | lam h =>
          cases h with
          | app_left h => cases h
          | app_right h => cases h
      | app_right h => cases h
  have hK₁ : K = exOuter ∨ K = .app (.var 0) (.app I (.var 0)) ∨
      K = .app (.app I (.var 0)) (.var 0) := by
    cases hk₁ with
    | inl eq => exact .inl eq.symm
    | inr h =>
      cases h with
      | app_left h =>
        cases h with
        | beta => exact .inr (.inl rfl)
        | app_left h => cases h with | lam h => cases h
        | app_right h => cases h
      | app_right h =>
        cases h with
        | beta => exact .inr (.inr rfl)
        | app_left h => cases h with | lam h => cases h
        | app_right h => cases h
  rcases hK₂ with rfl | rfl <;> rcases hK₁ with h | h | h <;> cases h

#print axioms church_rosser
#print axioms normalForm_unique
#print axioms step_not_diamond

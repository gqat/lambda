/-
  Parallel or is not a program.

  It answers true as soon as one of its two arguments does, even if the other one
  never answers. As a function on {⊥, true, false} there is nothing wrong with it,
  but no term of the simply typed λ-calculus with booleans and recursion is it.
  The reason is a relation on three runs of a program that every term keeps and
  parallel or does not.

  Here fix unrolls only n times, and the semantics is the family of those
  approximations, n = 0, 1, 2, …
-/

inductive Ty where
  /-- the booleans, with ⊥ -/
  | o
  /-- A → B -/
  | arrow (A B : Ty)

infixr:50 " ⇒ " => Ty.arrow

/-- x ∈ Γ, a de Bruijn index that knows its type. -/
inductive Var : List Ty → Ty → Type where
  | here : Var (A :: Γ) A
  | there : Var Γ A → Var (B :: Γ) A

/-- Γ ⊢ A, only the well typed terms exist. -/
inductive Term : List Ty → Ty → Type where
  | var : Var Γ A → Term Γ A
  | lam : Term (A :: Γ) B → Term Γ (A ⇒ B)
  | app : Term Γ (A ⇒ B) → Term Γ A → Term Γ B
  | true : Term Γ .o
  | false : Term Γ .o
  /-- if M then N else K, at the booleans -/
  | ite : Term Γ .o → Term Γ .o → Term Γ .o → Term Γ .o
  /-- fix M, recursion, M (M (M … ⊥)) -/
  | fix : Term Γ (A ⇒ A) → Term Γ A

/-! ## Values -/

inductive B where
  /-- no answer -/
  | bot
  | tt
  | ff
  deriving DecidableEq

/-- ⟦A⟧, all the functions, not only the continuous ones. -/
def Val : Ty → Type
  | .o => B
  | .arrow A C => Val A → Val C

/-- ⊥ at every type. -/
def bot : (A : Ty) → Val A
  | .o => B.bot
  | .arrow _ C => fun _ => bot C

/-- fⁿ ⊥ -/
def iter (f : Val A → Val A) : Nat → Val A
  | 0 => bot A
  | n + 1 => f (iter f n)

def choose : B → B → B → B
  | .bot, _, _ => .bot
  | .tt, x, _ => x
  | .ff, _, y => y

/-- ⟦Γ⟧ -/
def Env (Γ : List Ty) : Type := ∀ A, Var Γ A → Val A

def Env.nil : Env [] := fun _ x => nomatch x

def Env.cons (a : Val A) (ρ : Env Γ) : Env (A :: Γ)
  | _, .here => a
  | _, .there x => ρ _ x

/-- ⟦M⟧ρ with every fix unrolled n times. -/
def eval (n : Nat) : Term Γ A → Env Γ → Val A
  | .var x, ρ => ρ _ x
  | .lam M, ρ => fun a => eval n M (ρ.cons a)
  | .app M N, ρ => eval n M ρ (eval n N ρ)
  | .true, _ => B.tt
  | .false, _ => B.ff
  | .ite M N K, ρ => choose (eval n M ρ) (eval n N ρ) (eval n K ρ)
  | .fix M, ρ => iter (eval n M ρ) n

/-- ⟦M⟧ₙ for a closed M. -/
def run (M : Term [] A) (n : Nat) : Val A := eval n M Env.nil

/-! ## The order, ⊥ is below everything -/

/-- x ⊑ y, at A → C related arguments give related results. -/
def Le : (A : Ty) → Val A → Val A → Prop
  | .o, x, y => x = B.bot ∨ x = y
  | .arrow A C, f, g => ∀ a b, Le A a b → Le C (f a) (g b)

theorem Le.bot : ∀ (A : Ty) (y : Val A), Le A (bot A) y
  | .o, _ => .inl rfl
  | .arrow _ C, g => fun _ b _ => Le.bot C (g b)

theorem Le.choose {x x' y y' z z' : B} (hx : Le .o x x') (hy : Le .o y y')
    (hz : Le .o z z') : Le .o (choose x y z) (choose x' y' z') := by
  cases hx with
  | inl h => subst h; exact .inl rfl
  | inr h => subst h; cases x <;> first | exact .inl rfl | exact hy | exact hz

/-- More unrolling only adds answers. -/
theorem eval_le {n m : Nat} (le : n ≤ m) (M : Term Γ A) :
    ∀ {ρ σ : Env Γ}, (∀ C (x : Var Γ C), Le C (ρ C x) (σ C x)) →
      Le A (eval n M ρ) (eval m M σ) := by
  induction M with
  | var x => exact fun h => h _ x
  | lam _ ih =>
    intro ρ σ h a b hab
    apply ih
    intro C x
    cases x with
    | here => exact hab
    | there x => exact h _ x
  | app _ _ ihM ihN => exact fun h => ihM h _ _ (ihN h)
  | true => exact fun _ => .inr rfl
  | false => exact fun _ => .inr rfl
  | ite _ _ _ ihM ihN ihK => exact fun h => Le.choose (ihM h) (ihN h) (ihK h)
  | @fix _ C K ih =>
    intro ρ σ h
    have step : ∀ i j, i ≤ j →
        Le C (iter (eval n K ρ) i) (iter (eval m K σ) j) := by
      intro i
      induction i with
      | zero => exact fun _ _ => Le.bot _ _
      | succ i ihi =>
        intro j hj
        cases j with
        | zero => omega
        | succ j => exact ih h _ _ (ihi j (by omega))
    exact step n m le

/-! ## The relation -/

/-- R x y z. At the booleans, x = ⊥ or y = ⊥ or all three are equal. -/
def R : (A : Ty) → Val A → Val A → Val A → Prop
  | .o, x, y, z => x = B.bot ∨ y = B.bot ∨ (x = y ∧ y = z)
  | .arrow A C, f, g, h => ∀ a b c, R A a b c → R C (f a) (g b) (h c)

theorem R.bot : ∀ A, R A (bot A) (bot A) (bot A)
  | .o => .inl rfl
  | .arrow _ C => fun _ _ _ _ => R.bot C

theorem R.iter {f g h : Val A → Val A} (hf : R (A ⇒ A) f g h) :
    ∀ n, R A (iter f n) (iter g n) (iter h n)
  | 0 => R.bot A
  | n + 1 => hf _ _ _ (R.iter hf n)

theorem R.choose {x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : B} (hx : R .o x₁ x₂ x₃)
    (hy : R .o y₁ y₂ y₃) (hz : R .o z₁ z₂ z₃) :
    R .o (choose x₁ y₁ z₁) (choose x₂ y₂ z₂) (choose x₃ y₃ z₃) := by
  rcases hx with h | h | ⟨h, h'⟩
  · subst h; exact .inl rfl
  · subst h; exact .inr (.inl rfl)
  · subst h h'
    cases x₁
    · exact .inl rfl
    · exact hy
    · exact hz

/-- Every term keeps the relation. -/
theorem fundamental (n : Nat) (M : Term Γ A) :
    ∀ {ρ σ τ : Env Γ}, (∀ C (x : Var Γ C), R C (ρ C x) (σ C x) (τ C x)) →
      R A (eval n M ρ) (eval n M σ) (eval n M τ) := by
  induction M with
  | var x => exact fun h => h _ x
  | lam _ ih =>
    intro ρ σ τ h a b c habc
    apply ih
    intro C x
    cases x with
    | here => exact habc
    | there x => exact h _ x
  | app _ _ ihM ihN => exact fun h => ihM h _ _ _ (ihN h)
  | true => exact fun _ => .inr (.inr ⟨rfl, rfl⟩)
  | false => exact fun _ => .inr (.inr ⟨rfl, rfl⟩)
  | ite _ _ _ ihM ihN ihK => exact fun h => R.choose (ihM h) (ihN h) (ihK h)
  | fix _ ih => exact fun h => R.iter (ih h) n

/-! ## Parallel or -/

/-- Not a term, a Lean function on the three values. -/
def por : B → B → B
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, .ff => .ff
  | _, _ => .bot

theorem por_le (a a' b b' : B) :
    a = .bot ∨ a = a' → b = .bot ∨ b = b' → por a b = .bot ∨ por a b = por a' b' := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide

/-- It is monotone, so the order has nothing against it. -/
theorem por_monotone : Le (.o ⇒ .o ⇒ .o) por por :=
  fun a a' ha b b' hb => por_le a a' b b' ha hb

/-- The three lines that make a function a parallel or. -/
def ParallelOr (f : B → B → B) : Prop :=
  f .tt .bot = .tt ∧ f .bot .tt = .tt ∧ f .ff .ff = .ff

theorem por_parallel : ParallelOr por := ⟨rfl, rfl, rfl⟩

/-- A function that keeps R is not a parallel or. -/
theorem not_parallel (f : Val (.o ⇒ .o ⇒ .o)) (hf : R _ f f f) :
    ¬ ParallelOr f := by
  intro ⟨h₁, h₂, h₃⟩
  have a : R .o B.tt B.bot B.ff := .inr (.inl rfl)
  have b : R .o B.bot B.tt B.ff := .inl rfl
  have out : R .o (f .tt .bot) (f .bot .tt) (f .ff .ff) := hf _ _ _ a _ _ _ b
  rw [h₁, h₂, h₃] at out
  rcases out with h | h | ⟨_, h⟩ <;> cases h

/-- No closed term is a parallel or, even if each of the three answers may take
    its own number of unrollings. -/
theorem no_parallel_or (M : Term [] (.o ⇒ .o ⇒ .o)) :
    ¬ ∃ n m k, run M n .tt .bot = B.tt ∧ run M m .bot .tt = B.tt ∧
      run M k .ff .ff = B.ff := by
  intro ⟨n, m, k, h₁, h₂, h₃⟩
  -- an answer is still there with more unrolling, so take N = n + m + k for all
  have up : ∀ i, i ≤ n + m + k → ∀ (a b : B),
      Le .o (run M i a b) (run M (n + m + k) a b) := by
    intro i hi a b
    have le : Le _ (run M i) (run M (n + m + k)) :=
      eval_le hi M (fun _ x => nomatch x)
    have refl : ∀ x : B, Le .o x x := fun _ => .inr rfl
    exact le _ _ (refl a) _ _ (refl b)
  have more : ∀ {x y : B}, Le .o x y → x ≠ .bot → y = x :=
    fun h ne => h.elim (fun e => absurd e ne) Eq.symm
  apply not_parallel (run M (n + m + k))
    (fundamental _ M (fun _ x => nomatch x))
  refine ⟨?_, ?_, ?_⟩
  · exact (more (up n (by omega) .tt .bot) (by rw [h₁]; decide)).trans h₁
  · exact (more (up m (by omega) .bot .tt) (by rw [h₂]; decide)).trans h₂
  · exact (more (up k (by omega) .ff .ff) (by rw [h₃]; decide)).trans h₃

/-! ## What there is instead -/

abbrev Binary : Ty := .o ⇒ .o ⇒ .o

def x : Term [.o, .o] .o := .var (.there .here)
def y : Term [.o, .o] .o := .var .here

/-- λx y. if x then true else y, it looks at x first. -/
def leftOr : Term [] Binary := .lam (.lam (.ite x .true y))

/-- λx y. if y then true else x, it looks at y first. -/
def rightOr : Term [] Binary := .lam (.lam (.ite y .true x))

/-- λx y. true -/
def always : Term [] Binary := .lam (.lam .true)

/-- Any two of the three lines can be had, not all of them. -/
def table (f : B → B → B) : List B := [f .tt .bot, f .bot .tt, f .ff .ff]

example : table por = [.tt, .tt, .ff] := rfl
example : table (run leftOr 0) = [.tt, .bot, .ff] := rfl
example : table (run rightOr 0) = [.bot, .tt, .ff] := rfl
example : table (run always 0) = [.tt, .tt, .tt] := rfl

/-- Ω = fix (λz. z), the ⊥ of every type, no answer however long we wait. -/
def Ω : Term Γ A := .fix (.lam (.var .here))

example : run (A := .o) Ω 9 = B.bot := rfl

/-- fix (λr x y. if x then true else if y then r y x else r x y)
    tries to take turns, but it is stuck as soon as it looks at a ⊥. -/
def turns : Term [] Binary :=
  .fix (.lam (.lam (.lam
    (.ite (.var (.there .here)) .true
      (.ite (.var .here)
        (.app (.app (.var (.there (.there .here))) (.var .here)) (.var (.there .here)))
        (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here)))))))

example : table (run turns 0) = [.bot, .bot, .bot] := rfl
example : table (run turns 5) = [.tt, .bot, .bot] := rfl

/-- The full table of por, rows x and columns y in the order ⊥, true, false. -/
example : [B.bot, .tt, .ff].map (fun a => [B.bot, .tt, .ff].map (por a))
    = [[.bot, .tt, .bot], [.tt, .tt, .tt], [.bot, .tt, .ff]] := rfl

#print axioms no_parallel_or

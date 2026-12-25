/-
  Every System T program is continuous.

  System T is the simply typed λ-calculus with numbers and primitive recursion,
  here written with combinators. A program t of type (ℕ → ℕ) → ℕ gets a
  function α and reads only finitely much of it. There is a finite list I such
  that every β which agrees with α on I gets the same answer.

  The proof runs t a second time, on trees. A tree is a conversation with α,
  either an answer, or a question i with one subtree for every possible reply.
  Give t the input that asks instead of answering, and out comes the tree of
  everything t might ask. A logical relation says that the two runs agree.
-/

/-! ## System T with combinators -/

inductive Ty where
  /-- ℕ -/
  | ι
  /-- A → B -/
  | arrow (A B : Ty)

infixr:50 " ⇒ " => Ty.arrow

/-- Terms of type A. There are no variables, so every term is closed. -/
inductive Term : Ty → Type where
  | zero : Term .ι
  | succ : Term (.ι ⇒ .ι)
  /-- R f x 0 = x and R f x (n + 1) = f n (R f x n) -/
  | R : Term ((.ι ⇒ A ⇒ A) ⇒ A ⇒ .ι ⇒ A)
  /-- K x y = x -/
  | K : Term (A ⇒ B ⇒ A)
  /-- S x y z = x z (y z) -/
  | S : Term ((A ⇒ B ⇒ C) ⇒ (A ⇒ B) ⇒ A ⇒ C)
  | app : Term (A ⇒ B) → Term A → Term B

infixl:70 " ⬝ " => Term.app

/-- Primitive recursion on ℕ, for any X. -/
def recur (f : Nat → X → X) (x : X) : Nat → X
  | 0 => x
  | n + 1 => f n (recur f x n)

/-! ## The first meaning, functions on ℕ -/

/-- ⟦A⟧ -/
@[reducible] def Ty.set : Ty → Type
  | .ι => Nat
  | .arrow A B => A.set → B.set

/-- ⟦t⟧ -/
def Term.set : Term A → A.set
  | .zero => (0 : Nat)
  | .succ => Nat.succ
  | .R => fun f x n => recur f x n
  | .K => fun x _ => x
  | .S => fun x y z => x z (y z)
  | .app t u => t.set u.set

/-! ## Conversations -/

/-- A conversation with some α : ℕ → ℕ, that ends with an X. -/
inductive Tree (X : Type) where
  /-- the answer is x -/
  | leaf : X → Tree X
  /-- what is α i? go on with the subtree for the reply -/
  | ask : Nat → (Nat → Tree X) → Tree X

namespace Tree

/-- Have the conversation with α. -/
def run : Tree X → (Nat → Nat) → X
  | leaf x, _ => x
  | ask i next, α => run (next (α i)) α

/-- The places where α is asked, in order. -/
def asked : Tree X → (Nat → Nat) → List Nat
  | leaf _, _ => []
  | ask i next, α => i :: asked (next (α i)) α

/-- Go on with g x at the leaf x. -/
def bind : Tree X → (X → Tree Y) → Tree Y
  | leaf x, g => g x
  | ask i next, g => ask i fun j => bind (next j) g

theorem run_bind (d : Tree X) (g : X → Tree Y) (α : Nat → Nat) :
    (d.bind g).run α = (g (d.run α)).run α := by
  induction d with
  | leaf x => rfl
  | ask i next ih => exact ih (α i)

/-- A conversation only sees the places it asks about. -/
theorem run_agree (d : Tree X) (α β : Nat → Nat)
    (h : ∀ i ∈ d.asked α, β i = α i) : d.run β = d.run α := by
  induction d with
  | leaf x => rfl
  | ask i next ih =>
    have hi : β i = α i := h i (.head _)
    show (next (β i)).run β = (next (α i)).run α
    rw [hi]
    exact ih (α i) fun j hj => h j (.tail _ hj)

end Tree

/-! ## The second meaning, functions on conversations -/

/-- ⟦A⟧ again, with ℕ replaced by conversations that end with a number. -/
@[reducible] def Ty.tree : Ty → Type
  | .ι => Tree Nat
  | .arrow A B => A.tree → B.tree

/-- Tree.bind at every type, argument by argument on functions. -/
def Ty.bind : (A : Ty) → Tree Nat → (Nat → A.tree) → A.tree
  | .ι, d, g => Tree.bind d g
  | .arrow _ B, d, g => fun a => B.bind d fun n => g n a

/-- ⟦t⟧ on conversations. Only the numbers change, K and S stay the same. -/
def Term.tree : Term A → A.tree
  | .zero => Tree.leaf 0
  | .succ => fun d => Tree.bind d fun n => Tree.leaf (n + 1)
  | @R A => fun f x d => A.bind d (recur (fun n => f (Tree.leaf n)) x)
  | .K => fun x _ => x
  | .S => fun x y z => x z (y z)
  | .app t u => t.tree u.tree

/-- The input that asks: its value at n is the question "what is α n?". -/
def generic (d : Tree Nat) : Tree Nat := Tree.bind d fun i => Tree.ask i Tree.leaf

/-- Everything t might ask, and what it answers then. -/
def Term.dialogue (t : Term ((.ι ⇒ .ι) ⇒ .ι)) : Tree Nat := t.tree generic

/-! ## The two meanings agree -/

/-- x and X agree for α. At ℕ, X talking with α gives x. -/
def Agree (α : Nat → Nat) : (A : Ty) → A.set → A.tree → Prop
  | .ι, n, d => n = Tree.run d α
  | .arrow A B, f, F => ∀ x X, Agree α A x X → Agree α B (f x) (F X)

theorem Agree.bind (α : Nat → Nat) : ∀ (A : Ty) (g : Nat → A.set) (G : Nat → A.tree),
    (∀ n, Agree α A (g n) (G n)) → ∀ d, Agree α A (g (Tree.run d α)) (A.bind d G)
  | .ι, g, G, h, d => by
    show g (Tree.run d α) = Tree.run (Tree.bind d G) α
    rw [Tree.run_bind]
    exact h _
  | .arrow _ B, g, G, h, d => fun x X hx =>
    Agree.bind α B (fun n => g n x) (fun n => G n X) (fun n => h n x X hx) d

/-- Every term agrees with itself. -/
theorem Term.agree (α : Nat → Nat) : (t : Term A) → Agree α A t.set t.tree
  | .zero => rfl
  | .succ => by
    intro n d h
    subst h
    show _ = Tree.run (Tree.bind d _) α
    rw [Tree.run_bind]
    rfl
  | @R A => by
    intro f F hf x X hx n d hn
    subst hn
    apply Agree.bind α A (recur f x) (recur (fun n => F (Tree.leaf n)) X)
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => exact hf n (Tree.leaf n) rfl _ _ ih
  | .K => fun _ _ hx _ _ _ => hx
  | .S => fun _ _ hf _ _ hg _ _ hx => hf _ _ hx _ _ (hg _ _ hx)
  | .app t u => t.agree α _ _ (u.agree α)

/-- α agrees with the input that asks. -/
theorem agree_generic (α : Nat → Nat) : Agree α (.ι ⇒ .ι) α generic := by
  intro n d h
  subst h
  show α (Tree.run d α) = Tree.run (Tree.bind d _) α
  rw [Tree.run_bind]
  rfl

/-- The conversation computes the program. -/
theorem Term.dialogue_run (t : Term ((.ι ⇒ .ι) ⇒ .ι)) (α : Nat → Nat) :
    t.set α = t.dialogue.run α :=
  t.agree α α generic (agree_generic α)

/-- Every System T program of type (ℕ → ℕ) → ℕ is continuous. -/
theorem continuity (t : Term ((.ι ⇒ .ι) ⇒ .ι)) (α : Nat → Nat) :
    ∃ I : List Nat, ∀ β : Nat → Nat, (∀ i ∈ I, β i = α i) → t.set β = t.set α :=
  ⟨t.dialogue.asked α, fun β h => by
    rw [t.dialogue_run β, t.dialogue_run α]
    exact Tree.run_agree _ α β h⟩

/-- A finite list of numbers is bounded. -/
theorem bounded : ∀ I : List Nat, ∃ m, ∀ i ∈ I, i < m
  | [] => ⟨0, fun _ h => nomatch h⟩
  | j :: I =>
    let ⟨m, hm⟩ := bounded I
    ⟨max (j + 1) m, fun i hi => by
      cases hi with
      | head => exact Nat.le_max_left (j + 1) m
      | tail _ hi => exact Nat.lt_of_lt_of_le (hm i hi) (Nat.le_max_right _ _)⟩

/-- The usual form, β agrees with α on the first m places. -/
theorem modulus (t : Term ((.ι ⇒ .ι) ⇒ .ι)) (α : Nat → Nat) :
    ∃ m : Nat, ∀ β : Nat → Nat, (∀ i, i < m → β i = α i) → t.set β = t.set α :=
  let ⟨I, hI⟩ := continuity t α
  let ⟨m, hm⟩ := bounded I
  ⟨m, fun β h => hI β fun i hi => h i (hm i hi)⟩

/-! ## Examples -/

/-- I = S K K, the identity -/
def ident : Term (A ⇒ A) := Term.S (B := A ⇒ A) ⬝ .K ⬝ .K

def num : Nat → Term .ι
  | 0 => .zero
  | n + 1 => .succ ⬝ num n

/-- λα. 17 -/
def seventeen : Term ((.ι ⇒ .ι) ⇒ .ι) := .K ⬝ num 17

/-- λα. α 3 -/
def at3 : Term ((.ι ⇒ .ι) ⇒ .ι) := .S ⬝ ident ⬝ (.K ⬝ num 3)

/-- λα. α (α 0) -/
def twice : Term ((.ι ⇒ .ι) ⇒ .ι) := .S ⬝ ident ⬝ (.S ⬝ ident ⬝ (.K ⬝ num 0))

/-- λα. αⁿ 0 with n = α 0, that is R (K α) 0 (α 0) -/
def loop : Term ((.ι ⇒ .ι) ⇒ .ι) :=
  .S ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .R) ⬝ .K) ⬝ (.K ⬝ num 0)) ⬝ (.S ⬝ ident ⬝ (.K ⬝ num 0))

def plus2 (i : Nat) : Nat := i + 2

example : seventeen.set plus2 = 17 := rfl
example : seventeen.dialogue.asked plus2 = [] := rfl
example : at3.set plus2 = 5 := rfl
example : at3.dialogue.asked plus2 = [3] := rfl
example : twice.set plus2 = 4 := rfl
example : twice.dialogue.asked plus2 = [0, 2] := rfl

-- α 0 = 2, so α (α 0) = α 2 = 4, and α 0 is asked twice
example : loop.set plus2 = 4 := rfl
example : loop.dialogue.asked plus2 = [0, 0, 2] := rfl

-- the list depends on α, here the loop runs zero times and once
example : loop.dialogue.asked (fun _ => 0) = [0] := rfl
example : loop.dialogue.asked (fun i => i + 1) = [0, 0] := rfl

-- a β that differs from α away from 0 and 2 gets the same answer
example : loop.set (fun i => if i = 1 ∨ i = 3 then 99 else plus2 i) = 4 := rfl
-- one that differs at 2 does not
example : loop.set (fun i => if i = 2 then 99 else plus2 i) = 99 := rfl

#print axioms continuity
#print axioms modulus

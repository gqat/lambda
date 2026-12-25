/-
  The type that gave us recursion in fixpoint.ml, but inside of a logic.

    S ≅ (S → α)

  Lean rejects it as an inductive type, so here it is a hypothesis.
  From it every α is inhabited, including False. This is Curry's paradox.
-/

/-- A type that contains its own functions into `α`. -/
structure Self (α : Sort u) where
  S : Type v
  roll : (S → α) → S
  unroll : S → (S → α)
  β : ∀ f, unroll (roll f) = f

namespace Self

/-- `λx. x x` -/
def ω (s : Self α) : s.S → α := fun x => s.unroll x x

/-- `Ω = ω ω`, and it can have any type. -/
def Ω (s : Self α) : α := s.ω (s.roll s.ω)

/-- One β step takes Ω back to Ω. -/
theorem Ω_loop (s : Self α) : s.unroll (s.roll s.ω) (s.roll s.ω) = s.Ω := by
  rw [s.β]
  rfl

/-- `Y f = (λx. f (x x)) (λx. f (x x))` -/
def Y (s : Self α) (f : α → α) : α :=
  let half := fun x => f (s.unroll x x)
  half (s.roll half)

/-- `Y f = f (Y f)` -/
theorem Y_fix (s : Self α) (f : α → α) : s.Y f = f (s.Y f) := by
  show f (s.unroll (s.roll _) (s.roll _)) = _
  rw [s.β]
  rfl

end Self

/-- No such type exists for `False`, otherwise Ω would be a proof of it. -/
theorem no_self_false : Self.{0, v} False → False := fun s => s.Ω

/-- And none for `Bool`, because `not` has no fixed point. -/
theorem no_self_bool (s : Self Bool) : False := by
  have h := s.Y_fix not
  cases hb : s.Y not <;> simp [hb] at h

#print axioms no_self_false
#print axioms no_self_bool

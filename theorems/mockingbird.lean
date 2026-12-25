/-
  A forest with two birds.

    B x y z = x (y z)      the bluebird
    M x     = x x          the mockingbird

  Every bird of this forest is fond of some bird, M (B x M) for x.
  Smullyan asked if a single bird can find it for everyone, see conjectures.md.
-/

/-- Birds, and what `x` answers when it hears `y`. -/
class Forest (Bird : Type u) where
  call : Bird → Bird → Bird
  B : Bird
  M : Bird
  bluebird : ∀ x y z, call (call (call B x) y) z = call x (call y z)
  mockingbird : ∀ x, call M x = call x x

namespace Forest

variable {Bird : Type u} [Forest Bird]

local infixl:70 " ⬝ " => call

/-- `x` is fond of `y` when `x y = y`. -/
def Fond (x y : Bird) : Prop := x ⬝ y = y

/-- M (B x M) = B x M (B x M) = x (M (B x M)) -/
theorem fond (x : Bird) : Fond x (M ⬝ (B ⬝ x ⬝ M)) := by
  show x ⬝ (M ⬝ (B ⬝ x ⬝ M)) = M ⬝ (B ⬝ x ⬝ M)
  calc
    x ⬝ (M ⬝ (B ⬝ x ⬝ M)) = B ⬝ x ⬝ M ⬝ (B ⬝ x ⬝ M) := (bluebird ..).symm
    _ = M ⬝ (B ⬝ x ⬝ M) := (mockingbird _).symm

/-- Some bird is fond of itself, the answer to M (B M M). -/
theorem narcissist : ∃ x : Bird, Fond x x :=
  ⟨M ⬝ (B ⬝ M ⬝ M), (mockingbird _).symm.trans (fond M)⟩

/-- Θ is a sage when it finds a fixed point for every bird. -/
def Sage (Θ : Bird) : Prop := ∀ x, Fond x (Θ ⬝ x)

/-- One more bird is enough, a lark, with L x y = x (y y). -/
theorem sage_of_lark (L : Bird) (lark : ∀ x y : Bird, L ⬝ x ⬝ y = x ⬝ (y ⬝ y)) :
    Sage (B ⬝ M ⬝ L) := by
  intro x
  show x ⬝ (B ⬝ M ⬝ L ⬝ x) = B ⬝ M ⬝ L ⬝ x
  rw [bluebird, mockingbird]
  exact (lark x _).symm

end Forest

#print axioms Forest.fond
#print axioms Forest.narcissist
#print axioms Forest.sage_of_lark

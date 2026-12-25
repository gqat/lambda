module

public import RainbowK.Gen

@[expose] public section

/-! A balanced 10-colouring of `K_21` with no rainbow `K_5`: each vertex sees each colour
2 time(s). Row `a`, column `b` is the colour of the edge `ab`; the diagonal is unused. -/

namespace Rainbow811.K5

open Rainbow811

def tabla : List (List ℕ) :=
  [[0, 6, 4, 3, 1, 0, 7, 2, 7, 5, 8, 9, 3, 9, 0, 4, 2, 8, 6, 1, 5],
    [6, 0, 5, 4, 2, 9, 8, 0, 1, 9, 8, 1, 4, 3, 7, 7, 3, 5, 6, 0, 2],
    [4, 5, 0, 1, 2, 7, 1, 8, 0, 8, 3, 0, 9, 6, 5, 3, 2, 7, 9, 6, 4],
    [3, 4, 1, 0, 8, 6, 4, 7, 5, 1, 9, 0, 5, 2, 9, 7, 8, 0, 2, 3, 6],
    [1, 2, 2, 8, 0, 0, 5, 6, 3, 9, 7, 6, 0, 3, 1, 4, 7, 5, 8, 9, 4],
    [0, 9, 7, 6, 0, 0, 2, 3, 8, 1, 1, 5, 2, 7, 4, 9, 5, 6, 8, 4, 3],
    [7, 8, 1, 4, 5, 2, 0, 2, 6, 3, 7, 8, 4, 0, 6, 9, 0, 3, 5, 9, 1],
    [2, 0, 8, 7, 6, 3, 2, 0, 4, 6, 3, 1, 9, 4, 1, 5, 5, 8, 7, 0, 9],
    [7, 1, 0, 5, 3, 8, 6, 4, 0, 5, 0, 9, 2, 1, 3, 6, 9, 2, 4, 8, 7],
    [5, 9, 8, 1, 9, 1, 3, 6, 5, 0, 2, 7, 3, 4, 8, 0, 6, 4, 0, 2, 7],
    [8, 8, 3, 9, 7, 1, 7, 3, 0, 2, 0, 4, 6, 2, 0, 1, 4, 6, 5, 5, 9],
    [9, 1, 0, 0, 6, 5, 8, 1, 9, 7, 4, 0, 6, 7, 3, 2, 3, 4, 2, 5, 8],
    [3, 4, 9, 5, 0, 2, 4, 9, 2, 3, 6, 6, 0, 8, 5, 1, 8, 1, 7, 7, 0],
    [9, 3, 6, 2, 3, 7, 0, 4, 1, 4, 2, 7, 8, 0, 6, 5, 1, 9, 0, 8, 5],
    [0, 7, 5, 9, 1, 4, 6, 1, 3, 8, 0, 3, 5, 6, 0, 8, 7, 9, 4, 2, 2],
    [4, 7, 3, 7, 4, 9, 9, 5, 6, 0, 1, 2, 1, 5, 8, 0, 0, 2, 3, 6, 8],
    [2, 3, 2, 8, 7, 5, 0, 5, 9, 6, 4, 3, 8, 1, 7, 0, 0, 1, 9, 4, 6],
    [8, 5, 7, 0, 5, 6, 3, 8, 2, 4, 6, 4, 1, 9, 9, 2, 1, 0, 3, 7, 0],
    [6, 6, 9, 2, 8, 8, 5, 7, 4, 0, 5, 2, 7, 0, 4, 3, 9, 3, 0, 1, 1],
    [1, 0, 6, 3, 9, 4, 9, 0, 8, 2, 5, 5, 7, 8, 2, 6, 4, 7, 1, 0, 3],
    [5, 2, 4, 6, 4, 3, 1, 9, 7, 7, 9, 8, 0, 5, 2, 8, 6, 0, 1, 3, 0]]

/-- The entry `(a, b)` of the table. -/
def tn (a b : ℕ) : ℕ := (tabla.getD a []).getD b 0

/-- The colour of `ab` as a natural number below 10. -/
def t (a b : ℕ) : ℕ := tn a b % 10

/-- The colour of the edge `ab` of `K_21`. -/
def base (a b : Fin 21) : Fin 10 := ⟨t a.1 b.1, Nat.mod_lt _ (by norm_num)⟩

lemma base_symm : ∀ a b : Fin 21, base a b = base b a := by decide +kernel

lemma base_bal : ∀ (a : Fin 21) (i : Fin 10),
    (Finset.univ.filter fun b => b ≠ a ∧ base a b = i).card = 2 := by decide +kernel

end Rainbow811.K5

end

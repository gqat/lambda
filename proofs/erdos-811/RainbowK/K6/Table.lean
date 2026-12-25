module

public import RainbowK.Gen

@[expose] public section

/-! A balanced 15-colouring of `K_16` with no rainbow `K_6`: each vertex sees each colour
1 time(s). Row `a`, column `b` is the colour of the edge `ab`; the diagonal is unused. -/

namespace Rainbow811.K6

open Rainbow811

def tabla : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 5],
    [1, 0, 3, 4, 5, 6, 12, 8, 9, 10, 11, 7, 13, 14, 0, 2],
    [2, 3, 0, 5, 6, 7, 8, 4, 10, 11, 12, 13, 14, 0, 1, 9],
    [3, 4, 5, 0, 7, 8, 9, 10, 6, 12, 13, 14, 0, 1, 2, 11],
    [4, 5, 6, 7, 0, 9, 10, 11, 12, 3, 14, 0, 1, 2, 8, 13],
    [0, 6, 7, 8, 9, 0, 11, 12, 13, 14, 5, 1, 2, 3, 4, 10],
    [6, 12, 8, 9, 10, 11, 0, 13, 14, 0, 1, 2, 3, 4, 5, 7],
    [7, 8, 4, 10, 11, 12, 13, 0, 0, 1, 2, 3, 9, 5, 6, 14],
    [8, 9, 10, 6, 12, 13, 14, 0, 0, 2, 3, 4, 5, 11, 7, 1],
    [9, 10, 11, 12, 3, 14, 0, 1, 2, 0, 4, 5, 6, 7, 13, 8],
    [10, 11, 12, 13, 14, 5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 0],
    [11, 7, 13, 14, 0, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 12],
    [12, 13, 14, 0, 1, 2, 3, 9, 5, 6, 7, 8, 0, 10, 11, 4],
    [13, 14, 0, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 0, 12, 6],
    [14, 0, 1, 2, 8, 4, 5, 6, 7, 13, 9, 10, 11, 12, 0, 3],
    [5, 2, 9, 11, 13, 10, 7, 14, 1, 8, 0, 12, 4, 6, 3, 0]]

/-- The entry `(a, b)` of the table. -/
def tn (a b : ℕ) : ℕ := (tabla.getD a []).getD b 0

/-- The colour of `ab` as a natural number below 15. -/
def t (a b : ℕ) : ℕ := tn a b % 15

/-- The colour of the edge `ab` of `K_16`. -/
def base (a b : Fin 16) : Fin 15 := ⟨t a.1 b.1, Nat.mod_lt _ (by norm_num)⟩

lemma base_symm : ∀ a b : Fin 16, base a b = base b a := by decide +kernel

lemma base_bal : ∀ (a : Fin 16) (i : Fin 15),
    (Finset.univ.filter fun b => b ≠ a ∧ base a b = i).card = 1 := by decide +kernel

end Rainbow811.K6

end

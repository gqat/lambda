module

public import RainbowK.K6.P0
public import RainbowK.K6.P2
public import RainbowK.K6.P4
public import RainbowK.K6.P6
public import RainbowK.K6.P8
public import RainbowK.K6.P10
public import RainbowK.K6.P12
public import RainbowK.K6.P14

@[expose] public section

/-! `K_6` does not have the rainbow property of Erdős problem 811. -/

open Filter SimpleGraph

namespace Rainbow811.K6

open Rainbow811

lemma ok_piece : ∀ a < 16, ok t 16 5 [a] [] = true := by
  intro a ha
  interval_cases a
  exacts [ok_0, ok_1, ok_2, ok_3, ok_4, ok_5, ok_6, ok_7, ok_8, ok_9, ok_10, ok_11, ok_12, ok_13, ok_14, ok_15]

lemma base_libre : Libre 6 base := by
  intro f hf hN
  have hpairs : pairs 6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)] := by decide
  rw [hpairs] at hN
  have hval := hN.map Fin.val_injective
  have hne : ∀ i j : Fin 6, i ≠ j → (f i).val ≠ (f j).val :=
    fun i j h => Fin.val_ne_of_ne (hf.ne h)
  refine ok_sound t 16 5 [(f 0).val] [] [(f 1).val, (f 2).val, (f 3).val, (f 4).val, (f 5).val] (ok_piece _ (f 0).2) rfl ?_ ?_ ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact Fin.is_lt _
  · simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide), hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 1 5 (by decide), hne 2 0 (by decide), hne 2 1 (by decide), hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide), hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide), hne 3 4 (by decide), hne 3 5 (by decide), hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide), hne 4 5 (by decide), hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide), hne 5 4 (by decide)]
  · simpa [ext, new, base] using hval

lemma edges : (⊤ : SimpleGraph (Fin 6)).edgeSet.ncard = 15 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  rfl

/-- `K_6` does not have the rainbow property. -/
theorem not_rainbow : ¬ Erdos811.HasRainbowProperty (⊤ : SimpleGraph (Fin 6)) :=
  not_rainbow_of base (d := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) edges
    (by decide) base_symm base_libre base_bal (by intro n hn; omega)

end Rainbow811.K6

end

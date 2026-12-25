module

public import RainbowK.K5.P0
public import RainbowK.K5.P2
public import RainbowK.K5.P4
public import RainbowK.K5.P6
public import RainbowK.K5.P8
public import RainbowK.K5.P10
public import RainbowK.K5.P12
public import RainbowK.K5.P14
public import RainbowK.K5.P16
public import RainbowK.K5.P18
public import RainbowK.K5.P20

@[expose] public section

/-! `K_5` does not have the rainbow property of Erdős problem 811. -/

open Filter SimpleGraph

namespace Rainbow811.K5

open Rainbow811

lemma ok_piece : ∀ a < 21, ok t 21 4 [a] [] = true := by
  intro a ha
  interval_cases a
  exacts [ok_0, ok_1, ok_2, ok_3, ok_4, ok_5, ok_6, ok_7, ok_8, ok_9, ok_10, ok_11, ok_12, ok_13, ok_14, ok_15, ok_16, ok_17, ok_18, ok_19, ok_20]

lemma base_libre : Libre 5 base := by
  intro f hf hN
  have hpairs : pairs 5 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4)] := by decide
  rw [hpairs] at hN
  have hval := hN.map Fin.val_injective
  have hne : ∀ i j : Fin 5, i ≠ j → (f i).val ≠ (f j).val :=
    fun i j h => Fin.val_ne_of_ne (hf.ne h)
  refine ok_sound t 21 4 [(f 0).val] [] [(f 1).val, (f 2).val, (f 3).val, (f 4).val] (ok_piece _ (f 0).2) rfl ?_ ?_ ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact Fin.is_lt _
  · simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide), hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 2 0 (by decide), hne 2 1 (by decide), hne 2 3 (by decide), hne 2 4 (by decide), hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide), hne 3 4 (by decide), hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide)]
  · simpa [ext, new, base] using hval

lemma edges : (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard = 10 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  rfl

/-- `K_5` does not have the rainbow property. -/
theorem not_rainbow : ¬ Erdos811.HasRainbowProperty (⊤ : SimpleGraph (Fin 5)) :=
  not_rainbow_of base (d := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) edges
    (by decide) base_symm base_libre base_bal (by intro n hn; omega)

end Rainbow811.K5

end

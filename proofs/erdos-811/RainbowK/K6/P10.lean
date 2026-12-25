module

public import RainbowK.K6.Table

@[expose] public section

/-! The kernel search for rainbow `K_6` in the table, for first vertices 10..11. -/

namespace Rainbow811.K6

open Rainbow811

theorem ok_10 : ok t 16 5 [10] [] = true := by decide +kernel

theorem ok_11 : ok t 16 5 [11] [] = true := by decide +kernel

end Rainbow811.K6

end

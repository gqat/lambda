module

public import RainbowK.K6.Table

@[expose] public section

/-! The kernel search for rainbow `K_6` in the table, for first vertices 12..13. -/

namespace Rainbow811.K6

open Rainbow811

theorem ok_12 : ok t 16 5 [12] [] = true := by decide +kernel

theorem ok_13 : ok t 16 5 [13] [] = true := by decide +kernel

end Rainbow811.K6

end

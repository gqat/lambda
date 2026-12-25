module

public import RainbowK.K6.Table

@[expose] public section

/-! The kernel search for rainbow `K_6` in the table, for first vertices 14..15. -/

namespace Rainbow811.K6

open Rainbow811

theorem ok_14 : ok t 16 5 [14] [] = true := by decide +kernel

theorem ok_15 : ok t 16 5 [15] [] = true := by decide +kernel

end Rainbow811.K6

end

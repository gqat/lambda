module

public import RainbowK.K6.Table

@[expose] public section

/-! The kernel search for rainbow `K_6` in the table, for first vertices 4..5. -/

namespace Rainbow811.K6

open Rainbow811

theorem ok_4 : ok t 16 5 [4] [] = true := by decide +kernel

theorem ok_5 : ok t 16 5 [5] [] = true := by decide +kernel

end Rainbow811.K6

end

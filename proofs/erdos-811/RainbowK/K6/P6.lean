module

public import RainbowK.K6.Table

@[expose] public section

/-! The kernel search for rainbow `K_6` in the table, for first vertices 6..7. -/

namespace Rainbow811.K6

open Rainbow811

theorem ok_6 : ok t 16 5 [6] [] = true := by decide +kernel

theorem ok_7 : ok t 16 5 [7] [] = true := by decide +kernel

end Rainbow811.K6

end

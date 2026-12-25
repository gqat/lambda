module

public import RainbowK.K6.Table

@[expose] public section

/-! The kernel search for rainbow `K_6` in the table, for first vertices 8..9. -/

namespace Rainbow811.K6

open Rainbow811

theorem ok_8 : ok t 16 5 [8] [] = true := by decide +kernel

theorem ok_9 : ok t 16 5 [9] [] = true := by decide +kernel

end Rainbow811.K6

end

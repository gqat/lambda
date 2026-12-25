module

public import RainbowK.K6.Table

@[expose] public section

/-! The kernel search for rainbow `K_6` in the table, for first vertices 0..1. -/

namespace Rainbow811.K6

open Rainbow811

theorem ok_0 : ok t 16 5 [0] [] = true := by decide +kernel

theorem ok_1 : ok t 16 5 [1] [] = true := by decide +kernel

end Rainbow811.K6

end

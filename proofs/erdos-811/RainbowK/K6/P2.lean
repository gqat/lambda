module

public import RainbowK.K6.Table

@[expose] public section

/-! The kernel search for rainbow `K_6` in the table, for first vertices 2..3. -/

namespace Rainbow811.K6

open Rainbow811

theorem ok_2 : ok t 16 5 [2] [] = true := by decide +kernel

theorem ok_3 : ok t 16 5 [3] [] = true := by decide +kernel

end Rainbow811.K6

end

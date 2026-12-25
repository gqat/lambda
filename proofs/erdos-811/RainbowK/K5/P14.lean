module

public import RainbowK.K5.Table

@[expose] public section

/-! The kernel search for rainbow `K_5` in the table, for first vertices 14..15. -/

namespace Rainbow811.K5

open Rainbow811

theorem ok_14 : ok t 21 4 [14] [] = true := by decide +kernel

theorem ok_15 : ok t 21 4 [15] [] = true := by decide +kernel

end Rainbow811.K5

end

module

public import RainbowK.K5.Table

@[expose] public section

/-! The kernel search for rainbow `K_5` in the table, for first vertices 12..13. -/

namespace Rainbow811.K5

open Rainbow811

theorem ok_12 : ok t 21 4 [12] [] = true := by decide +kernel

theorem ok_13 : ok t 21 4 [13] [] = true := by decide +kernel

end Rainbow811.K5

end

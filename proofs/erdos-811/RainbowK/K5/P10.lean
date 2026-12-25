module

public import RainbowK.K5.Table

@[expose] public section

/-! The kernel search for rainbow `K_5` in the table, for first vertices 10..11. -/

namespace Rainbow811.K5

open Rainbow811

theorem ok_10 : ok t 21 4 [10] [] = true := by decide +kernel

theorem ok_11 : ok t 21 4 [11] [] = true := by decide +kernel

end Rainbow811.K5

end

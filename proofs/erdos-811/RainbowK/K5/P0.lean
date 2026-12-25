module

public import RainbowK.K5.Table

@[expose] public section

/-! The kernel search for rainbow `K_5` in the table, for first vertices 0..1. -/

namespace Rainbow811.K5

open Rainbow811

theorem ok_0 : ok t 21 4 [0] [] = true := by decide +kernel

theorem ok_1 : ok t 21 4 [1] [] = true := by decide +kernel

end Rainbow811.K5

end

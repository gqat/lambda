module

public import RainbowK.K5.Table

@[expose] public section

/-! The kernel search for rainbow `K_5` in the table, for first vertices 4..5. -/

namespace Rainbow811.K5

open Rainbow811

theorem ok_4 : ok t 21 4 [4] [] = true := by decide +kernel

theorem ok_5 : ok t 21 4 [5] [] = true := by decide +kernel

end Rainbow811.K5

end

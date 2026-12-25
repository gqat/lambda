module

public import RainbowK.K5.Table

@[expose] public section

/-! The kernel search for rainbow `K_5` in the table, for first vertices 8..9. -/

namespace Rainbow811.K5

open Rainbow811

theorem ok_8 : ok t 21 4 [8] [] = true := by decide +kernel

theorem ok_9 : ok t 21 4 [9] [] = true := by decide +kernel

end Rainbow811.K5

end

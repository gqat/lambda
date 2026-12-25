module

public import RainbowK.K5.Table

@[expose] public section

/-! The kernel search for rainbow `K_5` in the table, for first vertices 2..3. -/

namespace Rainbow811.K5

open Rainbow811

theorem ok_2 : ok t 21 4 [2] [] = true := by decide +kernel

theorem ok_3 : ok t 21 4 [3] [] = true := by decide +kernel

end Rainbow811.K5

end

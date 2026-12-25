module

public import RainbowK.K5.Table

@[expose] public section

/-! The kernel search for rainbow `K_5` in the table, for first vertices 16..17. -/

namespace Rainbow811.K5

open Rainbow811

theorem ok_16 : ok t 21 4 [16] [] = true := by decide +kernel

theorem ok_17 : ok t 21 4 [17] [] = true := by decide +kernel

end Rainbow811.K5

end

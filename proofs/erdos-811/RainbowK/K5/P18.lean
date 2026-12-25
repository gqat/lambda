module

public import RainbowK.K5.Table

@[expose] public section

/-! The kernel search for rainbow `K_5` in the table, for first vertices 18..19. -/

namespace Rainbow811.K5

open Rainbow811

theorem ok_18 : ok t 21 4 [18] [] = true := by decide +kernel

theorem ok_19 : ok t 21 4 [19] [] = true := by decide +kernel

end Rainbow811.K5

end

import OMAStatements.S_oeis_a254835

-- Problem: A254835, Barker's recurrence for n > 21 fails at n = 23.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! At n = 23 the recurrence asks for a(23) = 2*a(22) - 2*a(21) + 2*a(20) - a(19)
= 2*180 - 2*170 + 2*161 - 153 = 189, but the program gives a(23) = 187. -/

open OMA.S_oeis_a254835 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a254835.main) := by
  rintro ⟨hr, -⟩
  exact absurd (hr 23 (by norm_num)) (by decide +kernel)

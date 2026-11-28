import OMAStatements.S_oeis_a386368

/-! Evaluate at n = 3: a(0) = 0, a(1) = 1, a(2) = 16, a(3) = 246. -/

open OMA.S_oeis_a386368 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386368.main := by
  intro h
  have h3 := h 3 le_rfl
  have a0 : a 0 = 0 := by decide
  have a1 : a 1 = 1 := by decide
  have a2 : a 2 = 16 := by decide
  have a3 : a 3 = 246 := by decide
  norm_num [a0, a1, a2, a3] at h3

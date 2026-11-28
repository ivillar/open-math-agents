import OMAStatements.S_oeis_a227589

-- Problem: A227589, Barker's g.f. as printed has the wrong sign: it gives a(0) = -1, but a(0) is a natural number.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The denominator (x-1)^3*(x+1) has constant coefficient -1, so the constant coefficient of the
left side is -a(0) ≤ 0, while on the right side it is 1. -/

open OMA.S_oeis_a227589 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227589.main) := by
  rintro ⟨-, -, hgf⟩
  have h := congrArg constantCoeff hgf
  rw [map_mul, constantCoeff_mk] at h
  simp at h
  all_goals omega

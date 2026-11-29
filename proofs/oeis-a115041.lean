import OMAStatements.S_oeis_a115041
import Mathlib

/-!
OEIS A115041. For `p = 2`: `5^2 + 2 = 3^3`. For an odd prime `p = 2t + 1`:
`t^2 + p = (t + 1)^2`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a115041.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨t, rfl⟩
  · exact ⟨5, 3, 3, by norm_num, by norm_num⟩
  · exact ⟨t, t + 1, 2, le_refl _, by ring⟩

import OMAStatements.S_oeis_a089588
import Mathlib

-- Problem: A089588: a(n) = A089587(2^n+1) for n >= 0.
-- Upstream: formal-conjectures statements/oeis-a089588.lean:0 (declaration OMA.S_oeis_a089588.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! At k = 1 the conjecture says A089587(9) = 2. Modulo 9 the base 2 has 3 descents among
m = 1..8, while the base 7 has 6, so 2 does not maximize the count and A089587(9) ≠ 2. -/

namespace OMA.P_oeis_a089588

open OMA.S_oeis_a089588

theorem not_two : A089587 9 ≠ 2 := by
  intro h
  unfold A089587 at h
  simp only [show (9 : ℕ) ≠ 1 by decide, show (9 : ℕ) ≠ 2 by decide, if_false] at h
  set S := {k : ℕ | 0 < k ∧ k < 9 ∧ ∀ j : ℕ, 0 < j → j < 9 → descCount 9 j ≤ descCount 9 k}
  have ne : S.Nonempty := by
    by_contra hS
    rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [hS, Nat.sInf_empty] at h
    omega
  have hm := Nat.sInf_mem ne
  rw [h] at hm
  have h7 := hm.2.2 7 (by decide) (by decide)
  have e7 : descCount 9 7 = 6 := by decide
  have e2 : descCount 9 2 = 3 := by decide
  omega

end OMA.P_oeis_a089588

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089588.main) := by
  intro h
  have h1 := h 1
  exact OMA.P_oeis_a089588.not_two (by simpa [OMA.S_oeis_a089588.a] using h1)

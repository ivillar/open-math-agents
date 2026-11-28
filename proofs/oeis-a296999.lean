import OMAStatements.S_oeis_a296999

-- Problem: A296999, Barker's g.f. and recurrence from the closed form of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write m = 12 q + r. For each residue r, every term a(m + k) of the recurrence is a
polynomial in q of degree 8 (the indicator brackets are fixed by r), and the combination is
identically 0. The coefficients of the g.f. product vanish from x^24 on by the recurrence (the
denominator has degree 24 and the numerator degree 23), and the first 24 are checked from the
values a(0..23). -/

namespace OMA_A296999_Proof

open OMA.S_oeis_a296999 PowerSeries

theorem mod2 (q c : ℕ) : (12 * q + c) % 2 = c % 2 := by omega
theorem mod4 (q c : ℕ) : (12 * q + c) % 4 = c % 4 := by omega
theorem mod6 (q c : ℕ) : (12 * q + c) % 6 = c % 6 := by omega


set_option maxHeartbeats 0 in
theorem recD (m : ℕ) : (1 : ℚ) * a (m + 24) + (-3 : ℚ) * a (m + 23) + (1 : ℚ) * a (m + 22) + (4 : ℚ) * a (m + 21) + (-4 : ℚ) * a (m + 20) + (4 : ℚ) * a (m + 19) + (-5 : ℚ) * a (m + 18) + (-1 : ℚ) * a (m + 17) + (5 : ℚ) * a (m + 16) + (-6 : ℚ) * a (m + 15) + (10 : ℚ) * a (m + 14) + (-8 : ℚ) * a (m + 13) + (8 : ℚ) * a (m + 11) + (-10 : ℚ) * a (m + 10) + (6 : ℚ) * a (m + 9) + (-5 : ℚ) * a (m + 8) + (1 : ℚ) * a (m + 7) + (5 : ℚ) * a (m + 6) + (-4 : ℚ) * a (m + 5) + (4 : ℚ) * a (m + 4) + (-4 : ℚ) * a (m + 3) + (-1 : ℚ) * a (m + 2) + (3 : ℚ) * a (m + 1) + (-1 : ℚ) * a (m) = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ m = 12 * q + r :=
    ⟨m / 12, m % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 12).symm⟩
  interval_cases r <;> simp only [a, Nat.add_assoc, mod2, mod4, mod6] <;> norm_num <;> ring

set_option maxHeartbeats 0 in
theorem gf : PowerSeries.mk a * ((1 - X) ^ 9 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2) = (X ^ 2 * (1 + 14 * X + 176 * X ^ 2 + 893 * X ^ 3 + 2861 * X ^ 4 + 6847 * X ^ 5 + 12704 * X ^ 6 + 20412 * X ^ 7 + 27052 * X ^ 8 + 33142 * X ^ 9 + 33910 * X ^ 10 + 33289 * X ^ 11 + 26586 * X ^ 12 + 20709 * X ^ 13 + 12212 * X ^ 14 + 7178 * X ^ 15 + 2639 * X ^ 16 + 1094 * X ^ 17 + 134 * X ^ 18 + 68 * X ^ 19 - 3 * X ^ 20 + 2 * X ^ 21) : PowerSeries ℚ) := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) ^ 9 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2) = C (1 : ℚ) * (S * X ^ 0) + C (-3 : ℚ) * (S * X ^ 1) + C (1 : ℚ) * (S * X ^ 2) + C (4 : ℚ) * (S * X ^ 3) + C (-4 : ℚ) * (S * X ^ 4) + C (4 : ℚ) * (S * X ^ 5) + C (-5 : ℚ) * (S * X ^ 6) + C (-1 : ℚ) * (S * X ^ 7) + C (5 : ℚ) * (S * X ^ 8) + C (-6 : ℚ) * (S * X ^ 9) + C (10 : ℚ) * (S * X ^ 10) + C (-8 : ℚ) * (S * X ^ 11) + C (8 : ℚ) * (S * X ^ 13) + C (-10 : ℚ) * (S * X ^ 14) + C (6 : ℚ) * (S * X ^ 15) + C (-5 : ℚ) * (S * X ^ 16) + C (1 : ℚ) * (S * X ^ 17) + C (5 : ℚ) * (S * X ^ 18) + C (-4 : ℚ) * (S * X ^ 19) + C (4 : ℚ) * (S * X ^ 20) + C (-4 : ℚ) * (S * X ^ 21) + C (-1 : ℚ) * (S * X ^ 22) + C (3 : ℚ) * (S * X ^ 23) + C (-1 : ℚ) * (S * X ^ 24) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (X ^ 2 * (1 + 14 * X + 176 * X ^ 2 + 893 * X ^ 3 + 2861 * X ^ 4 + 6847 * X ^ 5 + 12704 * X ^ 6 + 20412 * X ^ 7 + 27052 * X ^ 8 + 33142 * X ^ 9 + 33910 * X ^ 10 + 33289 * X ^ 11 + 26586 * X ^ 12 + 20709 * X ^ 13 + 12212 * X ^ 14 + 7178 * X ^ 15 + 2639 * X ^ 16 + 1094 * X ^ 17 + 134 * X ^ 18 + 68 * X ^ 19 - 3 * X ^ 20 + 2 * X ^ 21) : PowerSeries ℚ) = (X ^ 2 : PowerSeries ℚ) * C (1 : ℚ) + (X ^ 3 : PowerSeries ℚ) * C (14 : ℚ) + (X ^ 4 : PowerSeries ℚ) * C (176 : ℚ) + (X ^ 5 : PowerSeries ℚ) * C (893 : ℚ) + (X ^ 6 : PowerSeries ℚ) * C (2861 : ℚ) + (X ^ 7 : PowerSeries ℚ) * C (6847 : ℚ) + (X ^ 8 : PowerSeries ℚ) * C (12704 : ℚ) + (X ^ 9 : PowerSeries ℚ) * C (20412 : ℚ) + (X ^ 10 : PowerSeries ℚ) * C (27052 : ℚ) + (X ^ 11 : PowerSeries ℚ) * C (33142 : ℚ) + (X ^ 12 : PowerSeries ℚ) * C (33910 : ℚ) + (X ^ 13 : PowerSeries ℚ) * C (33289 : ℚ) + (X ^ 14 : PowerSeries ℚ) * C (26586 : ℚ) + (X ^ 15 : PowerSeries ℚ) * C (20709 : ℚ) + (X ^ 16 : PowerSeries ℚ) * C (12212 : ℚ) + (X ^ 17 : PowerSeries ℚ) * C (7178 : ℚ) + (X ^ 18 : PowerSeries ℚ) * C (2639 : ℚ) + (X ^ 19 : PowerSeries ℚ) * C (1094 : ℚ) + (X ^ 20 : PowerSeries ℚ) * C (134 : ℚ) + (X ^ 21 : PowerSeries ℚ) * C (68 : ℚ) + (X ^ 22 : PowerSeries ℚ) * C (-3 : ℚ) + (X ^ 23 : PowerSeries ℚ) * C (2 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 24 with h | h
  · interval_cases n <;> norm_num [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A296999_Proof

open OMA.S_oeis_a296999 OMA_A296999_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a296999.main := by
  refine ⟨gf, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 25 := ⟨n - 25, by omega⟩
  rw [show m + 25 - 1 = m + 24 by omega, show m + 25 - 2 = m + 23 by omega, show m + 25 - 3 = m + 22 by omega, show m + 25 - 4 = m + 21 by omega, show m + 25 - 5 = m + 20 by omega, show m + 25 - 6 = m + 19 by omega, show m + 25 - 7 = m + 18 by omega, show m + 25 - 8 = m + 17 by omega, show m + 25 - 9 = m + 16 by omega, show m + 25 - 10 = m + 15 by omega, show m + 25 - 11 = m + 14 by omega, show m + 25 - 13 = m + 12 by omega, show m + 25 - 14 = m + 11 by omega, show m + 25 - 15 = m + 10 by omega, show m + 25 - 16 = m + 9 by omega, show m + 25 - 17 = m + 8 by omega, show m + 25 - 18 = m + 7 by omega, show m + 25 - 19 = m + 6 by omega, show m + 25 - 20 = m + 5 by omega, show m + 25 - 21 = m + 4 by omega, show m + 25 - 22 = m + 3 by omega, show m + 25 - 23 = m + 2 by omega, show m + 25 - 24 = m + 1 by omega]
  have h := recD (m + 1)
  simp only [show m + 1 + 24 = m + 25 by omega, show m + 1 + 23 = m + 24 by omega, show m + 1 + 22 = m + 23 by omega, show m + 1 + 21 = m + 22 by omega, show m + 1 + 20 = m + 21 by omega, show m + 1 + 19 = m + 20 by omega, show m + 1 + 18 = m + 19 by omega, show m + 1 + 17 = m + 18 by omega, show m + 1 + 16 = m + 17 by omega, show m + 1 + 15 = m + 16 by omega, show m + 1 + 14 = m + 15 by omega, show m + 1 + 13 = m + 14 by omega, show m + 1 + 11 = m + 12 by omega, show m + 1 + 10 = m + 11 by omega, show m + 1 + 9 = m + 10 by omega, show m + 1 + 8 = m + 9 by omega, show m + 1 + 7 = m + 8 by omega, show m + 1 + 6 = m + 7 by omega, show m + 1 + 5 = m + 6 by omega, show m + 1 + 4 = m + 5 by omega, show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h
  linarith

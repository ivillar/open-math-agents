import OMAStatements.S_oeis_a261951

-- Problem: A261951, Barker's recurrence and g.f. for the triangle expansion (program of the entry).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! By the definition, a(n) - a(n-2) is the increment `inc n` for n ≥ 3, and `inc` has period 8,
so a(n) - a(n-2) - a(n-8) + a(n-10) = inc n - inc (n-8) = 0 for n ≥ 11. The g.f. denominator is
1 - x^2 - x^8 + x^10, so the coefficients of the product vanish from x^11 on by the recurrence,
and the first 11 coefficients are checked from the values a(0..10). -/

namespace OMA_A261951_Proof

open OMA.S_oeis_a261951 PowerSeries

theorem inc_per (m : ℕ) : inc (m + 8) = inc m := by
  unfold inc
  split_ifs <;> omega

theorem rec11 (m : ℕ) : (a (m + 11) : ℤ) = a (m + 9) + a (m + 3) - a (m + 1) := by
  have h1 : a (m + 11) = a (m + 9) + inc (m + 11) := by first | rfl | simp [a] | rw [a]
  have h2 : a (m + 3) = a (m + 1) + inc (m + 3) := by first | rfl | simp [a] | rw [a]
  have h3 : inc (m + 11) = inc (m + 3) := inc_per (m + 3)
  rw [h1, h2, h3]
  push_cast
  ring

theorem v0 : a 0 = 1 := by decide
theorem v1 : a 1 = 3 := by decide
theorem v2 : a 2 = 9 := by decide
theorem v3 : a 3 = 12 := by decide
theorem v4 : a 4 = 24 := by decide
theorem v5 : a 5 = 24 := by decide
theorem v6 : a 6 = 39 := by decide
theorem v7 : a 7 = 27 := by decide
theorem v8 : a 8 = 54 := by decide
theorem v9 : a 9 = 33 := by decide
theorem v10 : a 10 = 69 := by decide

theorem recD (m : ℕ) : (1 : ℤ) * (a (m + 11) : ℤ) + (-1 : ℤ) * (a (m + 9) : ℤ) + (-1 : ℤ) * (a (m + 3) : ℤ) + (1 : ℤ) * (a (m + 1) : ℤ) = 0 := by
  have h := rec11 m
  push_cast at h ⊢
  linarith

theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) = 7 * X ^ 10 + 3 * X ^ 9 + 14 * X ^ 8 + 3 * X ^ 7 + 15 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 + 9 * X ^ 3 + 8 * X ^ 2 + 3 * X + 1 := by
  have el : ∀ S : PowerSeries ℤ, S * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) = C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 2) + C (-1 : ℤ) * (S * X ^ 8) + C (1 : ℤ) * (S * X ^ 10) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (7 * X ^ 10 + 3 * X ^ 9 + 14 * X ^ 8 + 3 * X ^ 7 + 15 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 + 9 * X ^ 3 + 8 * X ^ 2 + 3 * X + 1 : PowerSeries ℤ) = (X ^ 0 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 1 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 2 : PowerSeries ℤ) * C (8 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (9 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (15 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (12 : ℤ) + (X ^ 6 : PowerSeries ℤ) * C (15 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 8 : PowerSeries ℤ) * C (14 : ℤ) + (X ^ 9 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 10 : PowerSeries ℤ) * C (7 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A261951_Proof

open OMA.S_oeis_a261951 OMA_A261951_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a261951.main := by
  refine ⟨fun n hn => ?_, gf⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  rw [show m + 11 - 2 = m + 9 by omega, show m + 11 - 8 = m + 3 by omega,
    show m + 11 - 10 = m + 1 by omega]
  exact rec11 m

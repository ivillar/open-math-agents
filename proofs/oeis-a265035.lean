import OMAStatements.S_oeis_a265035

-- Problem: A265035, Mathar's closed form from the g.f. of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let g(0..4) = 1, 3, 6, 9, 11 and g(n) = 3 n - u(n+1) for n ≥ 5, with u = A010892. Since
u(k+2) = u(k+1) - u(k) and the denominator is (1 - x)^2 (1 - x + x^2), g satisfies the
recurrence of the denominator from n = 9 on; the first coefficients of g times the denominator
are those of the numerator, so the power series of g is the g.f. (The proof follows the one of
A301710, from the merged main branch.) -/

namespace OMA_A265035_Proof

open OMA.S_oeis_a265035 PowerSeries

theorem u_rec (k : ℕ) : A010892 (k + 2) = A010892 (k + 1) - A010892 k := by
  unfold A010892
  rw [show (k + 2) % 6 = (k % 6 + 2) % 6 by omega, show (k + 1) % 6 = (k % 6 + 1) % 6 by omega]
  have h : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize k % 6 = r at h ⊢
  interval_cases r <;> decide

/-- The closed form, with the first five terms of the data. -/
noncomputable def g (n : ℕ) : ℚ :=
  if n = 0 then 1 else if n = 1 then 3 else if n = 2 then 6 else if n = 3 then 9
  else if n = 4 then 11 else 3 * (n : ℚ) - (A010892 (n + 1) : ℚ)

theorem v0 : g 0 = 1 := by norm_num [g]
theorem v1 : g 1 = 3 := by norm_num [g]
theorem v2 : g 2 = 6 := by norm_num [g]
theorem v3 : g 3 = 9 := by norm_num [g]
theorem v4 : g 4 = 11 := by norm_num [g]
theorem v5 : g 5 = 14 := by norm_num [g, A010892]
theorem v6 : g 6 = 17 := by norm_num [g, A010892]
theorem v7 : g 7 = 21 := by norm_num [g, A010892]
theorem v8 : g 8 = 25 := by norm_num [g, A010892]

theorem g_big (n : ℕ) (h : 5 ≤ n) : g n = 3 * (n : ℚ) - (A010892 (n + 1) : ℚ) := by
  simp only [g, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
    show n ≠ 3 by omega, show n ≠ 4 by omega, if_false]

theorem recD (m : ℕ) : (1 : ℚ) * g (m + 9) + (-3 : ℚ) * g (m + 8) + (4 : ℚ) * g (m + 7) +
    (-3 : ℚ) * g (m + 6) + (1 : ℚ) * g (m + 5) = 0 := by
  rw [g_big (m + 9) (by omega), g_big (m + 8) (by omega), g_big (m + 7) (by omega),
    g_big (m + 6) (by omega), g_big (m + 5) (by omega)]
  have u0 := u_rec (m + 6)
  have u1 := u_rec (m + 7)
  have u2 := u_rec (m + 8)
  rw [show m + 6 + 2 = m + 8 by omega, show m + 6 + 1 = m + 7 by omega] at u0
  rw [show m + 7 + 2 = m + 9 by omega, show m + 7 + 1 = m + 8 by omega] at u1
  rw [show m + 8 + 2 = m + 10 by omega, show m + 8 + 1 = m + 9 by omega] at u2
  have U0 : ((A010892 (m + 8) : ℤ) : ℚ) = (A010892 (m + 7) : ℚ) - (A010892 (m + 6) : ℚ) := by
    rw [u0]; push_cast; ring
  have U1 : ((A010892 (m + 9) : ℤ) : ℚ) = (A010892 (m + 8) : ℚ) - (A010892 (m + 7) : ℚ) := by
    rw [u1]; push_cast; ring
  have U2 : ((A010892 (m + 10) : ℤ) : ℚ) = (A010892 (m + 9) : ℚ) - (A010892 (m + 8) : ℚ) := by
    rw [u2]; push_cast; ring
  rw [show m + 9 + 1 = m + 10 by omega, show m + 8 + 1 = m + 9 by omega,
    show m + 7 + 1 = m + 8 by omega, show m + 6 + 1 = m + 7 by omega,
    show m + 5 + 1 = m + 6 by omega]
  push_cast
  linarith

theorem gfg : PowerSeries.mk g * (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4) =
    (1 + X ^ 2 + 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7 - X ^ 8 : PowerSeries ℚ) := by
  have el : ∀ S : PowerSeries ℚ, S * (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4) =
      C (1 : ℚ) * (S * X ^ 0) + C (-3 : ℚ) * (S * X ^ 1) + C (4 : ℚ) * (S * X ^ 2) +
        C (-3 : ℚ) * (S * X ^ 3) + C (1 : ℚ) * (S * X ^ 4) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + X ^ 2 + 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7 - X ^ 8 : PowerSeries ℚ) =
      (X ^ 0 : PowerSeries ℚ) * C (1 : ℚ) + (X ^ 2 : PowerSeries ℚ) * C (1 : ℚ) +
        (X ^ 5 : PowerSeries ℚ) * C (2 : ℚ) + (X ^ 6 : PowerSeries ℚ) * C (-2 : ℚ) +
        (X ^ 7 : PowerSeries ℚ) * C (2 : ℚ) + (X ^ 8 : PowerSeries ℚ) * C (-1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A265035_Proof

open OMA.S_oeis_a265035 OMA_A265035_Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a265035.main := by
  intro n hn
  have hD : constantCoeff (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4 : PowerSeries ℚ) ≠ 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, constantCoeff_X, map_ofNat]
    norm_num
  have hA : PowerSeries.mk g =
      (1 + X ^ 2 + 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7 - X ^ 8 : PowerSeries ℚ) *
        (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4)⁻¹ :=
    (PowerSeries.eq_mul_inv_iff_mul_eq hD).mpr gfg
  have ha : a n = g n := by
    unfold a
    rw [← hA, coeff_mk]
  rw [ha, g_big n hn]

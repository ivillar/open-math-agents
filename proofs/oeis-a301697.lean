import OMAStatements.S_oeis_a301697

-- Problem: A301697, Mathar's closed form from the g.f. of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let g(0) = 1 and g(n) = (32 n - 3 u(n-1) + v(n-1))/6 for n > 0, with u = A010892 and
v = A049347. Since u(k+2) = u(k+1) - u(k) and v(k+2) = -v(k+1) - v(k), and the denominator is
(1 - x + x^2)(1 + x + x^2)(1 - x)^2, g satisfies the recurrence of the denominator from n = 7 on;
the first coefficients of g times the denominator are those of the numerator, so the power
series of g is the g.f. (The proof follows the one of A301710, from the merged main branch.) -/

namespace OMA_A301697_Proof

open OMA.S_oeis_a301697 PowerSeries

theorem u_rec (k : ℕ) : A010892 (k + 2) = A010892 (k + 1) - A010892 k := by
  unfold A010892
  rw [show (k + 2) % 6 = (k % 6 + 2) % 6 by omega, show (k + 1) % 6 = (k % 6 + 1) % 6 by omega]
  have h : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize k % 6 = r at h ⊢
  interval_cases r <;> decide

theorem v_rec (k : ℕ) : A049347 (k + 2) = -A049347 (k + 1) - A049347 k := by
  unfold A049347
  split_ifs <;> omega

/-- The closed form, with g(0) = 1. -/
noncomputable def g (n : ℕ) : ℚ :=
  if n = 0 then 1 else (32 * (n : ℚ) - 3 * (A010892 (n - 1) : ℚ) + (A049347 (n - 1) : ℚ)) / 6

theorem v0 : g 0 = 1 := by norm_num [g]
theorem v1 : g 1 = 5 := by norm_num [g, A010892, A049347]
theorem v2 : g 2 = 10 := by norm_num [g, A010892, A049347]
theorem v3 : g 3 = 16 := by norm_num [g, A010892, A049347]
theorem v4 : g 4 = 22 := by norm_num [g, A010892, A049347]
theorem v5 : g 5 = 27 := by norm_num [g, A010892, A049347]
theorem v6 : g 6 = 32 := by norm_num [g, A010892, A049347]

theorem recD (m : ℕ) : (1 : ℚ) * g (m + 7) + (-2 : ℚ) * g (m + 6) + (2 : ℚ) * g (m + 5) +
    (-2 : ℚ) * g (m + 4) + (2 : ℚ) * g (m + 3) + (-2 : ℚ) * g (m + 2) + (1 : ℚ) * g (m + 1) = 0 := by
  have u0 := u_rec m
  have u1 := u_rec (m + 1)
  have u2 := u_rec (m + 2)
  have u3 := u_rec (m + 3)
  have u4 := u_rec (m + 4)
  have w0 := v_rec m
  have w1 := v_rec (m + 1)
  have w2 := v_rec (m + 2)
  have w3 := v_rec (m + 3)
  have w4 := v_rec (m + 4)
  simp only [g, show m + 7 ≠ 0 by omega, show m + 6 ≠ 0 by omega, show m + 5 ≠ 0 by omega,
    show m + 4 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 2 ≠ 0 by omega,
    show m + 1 ≠ 0 by omega, if_false, show m + 7 - 1 = m + 6 by omega,
    show m + 6 - 1 = m + 5 by omega, show m + 5 - 1 = m + 4 by omega,
    show m + 4 - 1 = m + 3 by omega, show m + 3 - 1 = m + 2 by omega,
    show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
  rw [show m + 1 + 2 = m + 3 by omega] at u1 w1
  rw [show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega] at u2 w2
  rw [show m + 3 + 2 = m + 5 by omega, show m + 3 + 1 = m + 4 by omega] at u3 w3
  rw [show m + 4 + 2 = m + 6 by omega, show m + 4 + 1 = m + 5 by omega] at u4 w4
  rw [show m + 1 + 1 = m + 2 by omega] at u1 w1
  have U0 : ((A010892 (m + 2) : ℤ) : ℚ) = (A010892 (m + 1) : ℚ) - (A010892 m : ℚ) := by
    rw [u0]; push_cast; ring
  have U1 : ((A010892 (m + 3) : ℤ) : ℚ) = (A010892 (m + 2) : ℚ) - (A010892 (m + 1) : ℚ) := by
    rw [u1]; push_cast; ring
  have U2 : ((A010892 (m + 4) : ℤ) : ℚ) = (A010892 (m + 3) : ℚ) - (A010892 (m + 2) : ℚ) := by
    rw [u2]; push_cast; ring
  have U3 : ((A010892 (m + 5) : ℤ) : ℚ) = (A010892 (m + 4) : ℚ) - (A010892 (m + 3) : ℚ) := by
    rw [u3]; push_cast; ring
  have U4 : ((A010892 (m + 6) : ℤ) : ℚ) = (A010892 (m + 5) : ℚ) - (A010892 (m + 4) : ℚ) := by
    rw [u4]; push_cast; ring
  have W0 : ((A049347 (m + 2) : ℤ) : ℚ) = -(A049347 (m + 1) : ℚ) - (A049347 m : ℚ) := by
    rw [w0]; push_cast; ring
  have W1 : ((A049347 (m + 3) : ℤ) : ℚ) = -(A049347 (m + 2) : ℚ) - (A049347 (m + 1) : ℚ) := by
    rw [w1]; push_cast; ring
  have W2 : ((A049347 (m + 4) : ℤ) : ℚ) = -(A049347 (m + 3) : ℚ) - (A049347 (m + 2) : ℚ) := by
    rw [w2]; push_cast; ring
  have W3 : ((A049347 (m + 5) : ℤ) : ℚ) = -(A049347 (m + 4) : ℚ) - (A049347 (m + 3) : ℚ) := by
    rw [w3]; push_cast; ring
  have W4 : ((A049347 (m + 6) : ℤ) : ℚ) = -(A049347 (m + 5) : ℚ) - (A049347 (m + 4) : ℚ) := by
    rw [w4]; push_cast; ring
  push_cast
  linarith

theorem gfg : PowerSeries.mk g * (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1) =
    (X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) := by
  have el : ∀ S : PowerSeries ℚ,
      S * (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1) =
        C (1 : ℚ) * (S * X ^ 0) + C (-2 : ℚ) * (S * X ^ 1) + C (2 : ℚ) * (S * X ^ 2) +
          C (-2 : ℚ) * (S * X ^ 3) + C (2 : ℚ) * (S * X ^ 4) + C (-2 : ℚ) * (S * X ^ 5) +
          C (1 : ℚ) * (S * X ^ 6) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) =
      (X ^ 0 : PowerSeries ℚ) * C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * C (3 : ℚ) +
        (X ^ 2 : PowerSeries ℚ) * C (2 : ℚ) + (X ^ 3 : PowerSeries ℚ) * C (4 : ℚ) +
        (X ^ 4 : PowerSeries ℚ) * C (2 : ℚ) + (X ^ 5 : PowerSeries ℚ) * C (3 : ℚ) +
        (X ^ 6 : PowerSeries ℚ) * C (1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A301697_Proof

open OMA.S_oeis_a301697 OMA_A301697_Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a301697.main := by
  intro n hn
  have hD : constantCoeff
      (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1 : PowerSeries ℚ) ≠ 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, constantCoeff_X, map_ofNat]
    norm_num
  have hA : PowerSeries.mk g =
      (X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) *
        (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1)⁻¹ :=
    (PowerSeries.eq_mul_inv_iff_mul_eq hD).mpr gfg
  have ha : a n = g n := by
    unfold a
    rw [← hA, coeff_mk]
  rw [ha]
  simp only [g, show n ≠ 0 by omega, if_false]
  ring

import OMAStatements.S_oeis_a228012

-- Problem: A228012, Barker's closed form and g.f. from the Schaal-Vestal formula of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! With e(n) = (-1)^n and s(n) = 0, 2, 0, -2 for n ≡ 0, 1, 2, 3 (mod 4), which is
i(-i)^n - i i^n, the formula ceiling(ceiling(n/2)*n/2) equals
h(n) = (2n^2 + n + 1 - e(n)(1 + n) + s(n))/8 (check on n = 4q + r for each r). This is the
closed form. The quasi-polynomial h satisfies the recurrence of the g.f. denominator (check on
n = 4q + r), which gives the coefficients of the product from x^12 on; the first 12 are
computed. -/

namespace OMA_A228012_Proof

open OMA.S_oeis_a228012 PowerSeries

def e (n : ℕ) : ℚ := if n % 2 = 0 then 1 else -1
def s (n : ℕ) : ℚ := if n % 4 = 1 then 2 else if n % 4 = 3 then -2 else 0
def h (n : ℕ) : ℚ := (2 * (n : ℚ) ^ 2 + n + 1 - e n * (1 + n) + s n) / 8

theorem mod2 (q c : ℕ) : (4 * q + c) % 2 = c % 2 := by omega
theorem mod4 (q c : ℕ) : (4 * q + c) % 4 = c % 4 := by omega

theorem g_eq (n : ℕ) : ((((n + 1) / 2 * n + 1) / 2 : ℕ) : ℚ) = h n := by
  obtain ⟨q, hq | hq | hq | hq⟩ : ∃ q, n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 :=
    ⟨n / 4, by omega⟩
  · subst hq
    rw [show (4 * q + 1) / 2 = 2 * q by omega, show 2 * q * (4 * q) + 1 = 1 + 4 * q ^ 2 * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
    simp only [h, e, s, show 4 * q % 2 = 0 by omega, show 4 * q % 4 = 0 by omega]
    norm_num
    ring
  · subst hq
    rw [show (4 * q + 1 + 1) / 2 = 2 * q + 1 by omega,
      show (2 * q + 1) * (4 * q + 1) + 1 = 0 + (4 * q ^ 2 + 3 * q + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
    simp only [h, e, s, mod2, mod4]
    norm_num
    ring
  · subst hq
    rw [show (4 * q + 2 + 1) / 2 = 2 * q + 1 by omega,
      show (2 * q + 1) * (4 * q + 2) + 1 = 1 + (4 * q ^ 2 + 4 * q + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
    simp only [h, e, s, mod2, mod4]
    norm_num
    ring
  · subst hq
    rw [show (4 * q + 3 + 1) / 2 = 2 * q + 2 by omega,
      show (2 * q + 2) * (4 * q + 3) + 1 = 1 + (4 * q ^ 2 + 7 * q + 3) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
    simp only [h, e, s, mod2, mod4]
    norm_num
    ring

theorem a_big (n : ℕ) (hn : 5 ≤ n) : a n = ((n + 1) / 2 * n + 1) / 2 := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem eI (n : ℕ) : ((-1 : ℂ) ^ n = ((e n : ℚ) : ℂ)) ∧
    Complex.I * (-Complex.I) ^ n - Complex.I * Complex.I ^ n = ((s n : ℚ) : ℂ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have h4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
  have hm4 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  have h1 : Complex.I ^ (4 * q + r) = Complex.I ^ r := by
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have h2 : (-Complex.I) ^ (4 * q + r) = (-Complex.I) ^ r := by
    rw [pow_add, pow_mul, h4, one_pow, one_mul]
  have h3 : (-1 : ℂ) ^ (4 * q + r) = (-1 : ℂ) ^ r := by
    rw [pow_add, pow_mul, hm4, one_pow, one_mul]
  have he : e (4 * q + r) = e r := by simp only [e, mod2]
  have hs : s (4 * q + r) = s r := by simp only [s, mod4]
  rw [h1, h2, h3, he, hs]
  interval_cases r <;> simp [e, s, pow_succ, Complex.ext_iff] <;> norm_num

theorem v0 : a 0 = 0 := by decide
theorem v1 : a 1 = 0 := by decide
theorem v2 : a 2 = 1 := by decide
theorem v3 : a 3 = 4 := by decide
theorem v4 : a 4 = 5 := by decide
theorem v5 : a 5 = 8 := by decide
theorem v6 : a 6 = 9 := by decide
theorem v7 : a 7 = 14 := by decide
theorem v8 : a 8 = 16 := by decide
theorem v9 : a 9 = 23 := by decide
theorem v10 : a 10 = 25 := by decide
theorem v11 : a 11 = 33 := by decide

theorem recH (m : ℕ) : (-1 : ℚ) * h (m + 12) + (1 : ℚ) * h (m + 11) + (1 : ℚ) * h (m + 10) + (-1 : ℚ) * h (m + 9) + (1 : ℚ) * h (m + 8) + (-1 : ℚ) * h (m + 7) + (-1 : ℚ) * h (m + 6) + (1 : ℚ) * h (m + 5) = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r :=
    ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 4).symm⟩
  interval_cases r <;> simp only [h, e, s, Nat.add_assoc, mod2, mod4] <;> norm_num <;> ring

theorem recD (m : ℕ) : (-1 : ℤ) * (a (m + 12) : ℤ) + (1 : ℤ) * (a (m + 11) : ℤ) + (1 : ℤ) * (a (m + 10) : ℤ) + (-1 : ℤ) * (a (m + 9) : ℤ) + (1 : ℤ) * (a (m + 8) : ℤ) + (-1 : ℤ) * (a (m + 7) : ℤ) + (-1 : ℤ) * (a (m + 6) : ℤ) + (1 : ℤ) * (a (m + 5) : ℤ) = 0 := by
  have hh := recH m
  have E : ∀ k, 5 ≤ k → ((a k : ℤ) : ℚ) = OMA_A228012_Proof.h k := fun k hk => by
    rw [a_big k hk]; exact_mod_cast g_eq k
  rw [← E (m + 12) (by omega)] at hh
  rw [← E (m + 11) (by omega)] at hh
  rw [← E (m + 10) (by omega)] at hh
  rw [← E (m + 9) (by omega)] at hh
  rw [← E (m + 8) (by omega)] at hh
  rw [← E (m + 7) (by omega)] at hh
  rw [← E (m + 6) (by omega)] at hh
  rw [← E (m + 5) (by omega)] at hh
  exact_mod_cast hh

theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + 1)) = (X ^ 2 * (X ^ 9 - 2 * X ^ 7 - X ^ 6 + X ^ 5 + X ^ 4 - 3 * X - 1) : PowerSeries ℤ) := by
  have el : ∀ S : PowerSeries ℤ, S * ((X - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + 1)) = C (-1 : ℤ) * (S * X ^ 0) + C (1 : ℤ) * (S * X ^ 1) + C (1 : ℤ) * (S * X ^ 2) + C (-1 : ℤ) * (S * X ^ 3) + C (1 : ℤ) * (S * X ^ 4) + C (-1 : ℤ) * (S * X ^ 5) + C (-1 : ℤ) * (S * X ^ 6) + C (1 : ℤ) * (S * X ^ 7) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (X ^ 2 * (X ^ 9 - 2 * X ^ 7 - X ^ 6 + X ^ 5 + X ^ 4 - 3 * X - 1) : PowerSeries ℤ) = (X ^ 2 : PowerSeries ℤ) * C (-1 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (-3 : ℤ) + (X ^ 6 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 8 : PowerSeries ℤ) * C (-1 : ℤ) + (X ^ 9 : PowerSeries ℤ) * C (-2 : ℤ) + (X ^ 11 : PowerSeries ℤ) * C (1 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A228012_Proof

open OMA.S_oeis_a228012 OMA_A228012_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a228012.main := by
  refine ⟨fun n hn => ?_, gf⟩
  have hA : (a n : ℂ) = ((h n : ℚ) : ℂ) := by
    rw [a_big n hn, ← g_eq n]
    push_cast
    rfl
  obtain ⟨h1, h2⟩ := eI n
  rw [hA, eq_div_iff (by norm_num : (8 : ℂ) ≠ 0)]
  simp only [h]
  push_cast
  linear_combination (1 + (n : ℂ)) * h1 - h2

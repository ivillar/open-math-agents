import OMAStatements.S_oeis_a226264

/-!
Proof of Barker's conjectures for A226264. With t = 2^(-n) and f(k) = 1 - (t/2)*2^k, the two q-Pochhammer
products are R = Product_{k<n} f(k) and S = Product_{k<n} f(k+1), so R*f(n) = f(0)*S, where f(n) = 1/2 and
f(0) = 1 - t/2; S is not 0 since t*2^k <= 1/2 for k < n. Hence a(n) = 12*2^n*2*(1 - t/2) = 12*(2^(n+1) - 1).
The recurrence and the generating function follow from the closed form.
-/

namespace OMA.A226264Aux

open OMA.S_oeis_a226264

theorem closed (n : ℕ) : a n = 12 * (2 ^ (1 + n) - 1) := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = (2 : ℚ) ^ (-(n : ℤ)) := ⟨_, rfl⟩
  have htn : t * 2 ^ n = 1 := by
    rw [ht, zpow_neg, ← zpow_natCast]
    exact inv_mul_cancel₀ (zpow_ne_zero _ two_ne_zero)
  have h2t : (2 : ℚ) ^ (-((n : ℤ) + 1)) = t / 2 := by
    rw [ht, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]
    ring
  have hpos : 0 < t := by rw [ht]; positivity
  unfold a QP
  rw [h2t, ← ht]
  have hR : ∏ k ∈ Finset.range n, (1 - t / 2 * (2 : ℚ) ^ k) =
      2 * (1 - t / 2) * ∏ k ∈ Finset.range n, (1 - t * (2 : ℚ) ^ k) := by
    have e1 := Finset.prod_range_succ (fun k => 1 - t / 2 * (2 : ℚ) ^ k) n
    have e2 := Finset.prod_range_succ' (fun k => 1 - t / 2 * (2 : ℚ) ^ k) n
    have e3 : (1 - t / 2 * (2 : ℚ) ^ n) = 1 / 2 := by linear_combination (-1 / 2 : ℚ) * htn
    have e4 : ∏ k ∈ Finset.range n, (1 - t / 2 * (2 : ℚ) ^ (k + 1)) =
        ∏ k ∈ Finset.range n, (1 - t * (2 : ℚ) ^ k) :=
      Finset.prod_congr rfl (fun k _ => by rw [pow_succ]; ring)
    rw [e3] at e1
    rw [e4] at e2
    simp only [pow_zero, mul_one] at e2
    linear_combination 2 * e2 - 2 * e1
  have hS : ∏ k ∈ Finset.range n, (1 - t * (2 : ℚ) ^ k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    have e : t * 2 ^ k * 2 ^ (n - k) = 1 := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.le, htn]
    have h2 : (2 : ℚ) ≤ 2 ^ (n - k) := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 < t * 2 ^ k := by positivity
    nlinarith
  rw [hR]
  have e5 : ((2 : ℚ) ^ (n + 3)) ^ n = ((2 : ℚ) ^ (n + 2)) ^ n * 2 ^ n := by
    rw [← mul_pow, ← pow_succ]
  rw [e5]
  have h6 : ((2 : ℚ) ^ (n + 2)) ^ n ≠ 0 := by positivity
  field_simp
  rw [pow_add]
  linear_combination (-12 : ℚ) * htn

end OMA.A226264Aux

open PowerSeries OMA.S_oeis_a226264 OMA.A226264Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a226264.main := by
  refine ⟨fun n _ => closed n, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [closed, closed, closed, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
    ring
  · have hfun : (fun n => if n = 0 then (0 : ℚ) else a n) =
        fun n => if n = 0 then (0 : ℚ) else 12 * (2 ^ (1 + n) - 1) := by
      funext n
      rw [closed]
    rw [hfun]
    ext m
    rw [show ((1 - X) * (1 - 2 * X) : ℚ⟦X⟧) = 1 - (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 3 * X ^ 1 +
        (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2 * X ^ 2 by
          rw [map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 3, map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2]
          ring,
      show (12 * X * (3 - 2 * X) : ℚ⟦X⟧) = (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 36 * X ^ 1 -
        (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 24 * X ^ 2 by
          rw [map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 36, map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 24]
          ring]
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, PowerSeries.coeff_C_mul,
      show ∀ F : ℚ⟦X⟧, ∀ c : ℚ, F * ((PowerSeries.C : ℚ →+* ℚ⟦X⟧) c * X ^ 1) =
        (PowerSeries.C : ℚ →+* ℚ⟦X⟧) c * (F * X ^ 1) from fun F c => by ring,
      show ∀ F : ℚ⟦X⟧, ∀ c : ℚ, F * ((PowerSeries.C : ℚ →+* ℚ⟦X⟧) c * X ^ 2) =
        (PowerSeries.C : ℚ →+* ℚ⟦X⟧) c * (F * X ^ 2) from fun F c => by ring]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_C]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with h | h | h | h
    · subst h
      norm_num
    · subst h
      norm_num
    · subst h
      norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      simp
      ring

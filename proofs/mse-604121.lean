import OMAStatements.S_mse_604121
import Mathlib

-- Problem: mse-604121, for every c > 0 there are an m and infinitely many rationals q with
-- denominator at most m and |q sin q| < c.
-- Credit: @ivillar
--
-- Take an integer L > (π + 1) / c and the irrational ξ = L π. Dirichlet's theorem gives infinitely
-- many j / k with |ξ - j / k| < 1 / k², i.e. |k ξ - j| < 1 / k. Put r = j / L (denominator at
-- most L). Then |r - k π| = |k ξ - j| / L ≤ 1 / (k L), so |sin r| ≤ 1 / (k L) and
-- |r| ≤ k π + 1, whence |r sin r| ≤ (π + 1) / L < c. Distinct approximations j / k have distinct
-- numerators j (two of them with denominators k₁ < k₂ would give 3 ≤ (k₂ - k₁) ξ < 2), so the
-- values r are distinct.

namespace MSE604121

lemma approx_bound (ξ : ℝ) (j : ℤ) (k : ℕ) (hk : 0 < k)
    (h : |ξ - (j : ℝ) / k| < 1 / (k : ℝ) ^ 2) : |(k : ℝ) * ξ - j| < 1 / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) * ξ - j = k * (ξ - j / k) := by field_simp
  rw [e, abs_mul, abs_of_pos hkR]
  have e2 : (k : ℝ) * (1 / (k : ℝ) ^ 2) = 1 / k := by
    rw [sq, one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hkR.ne', one_mul]
  rw [← e2]
  exact mul_lt_mul_of_pos_left h hkR

lemma num_inj (ξ : ℝ) (hξ : 3 ≤ ξ) :
    Set.InjOn (fun q : ℚ => q.num) {q : ℚ | |ξ - q| < 1 / (q.den : ℝ) ^ 2} := by
  intro q1 h1 q2 h2 heq
  simp only [Set.mem_ofPred_eq] at h1 h2 heq
  rw [Rat.cast_def] at h1 h2
  have b1 := approx_bound ξ q1.num q1.den q1.pos h1
  have b2 := approx_bound ξ q2.num q2.den q2.pos h2
  rw [← heq] at b2
  have hk1 : (1 : ℝ) ≤ q1.den := by exact_mod_cast q1.pos
  have hk2 : (1 : ℝ) ≤ q2.den := by exact_mod_cast q2.pos
  have i1 : 1 / (q1.den : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
  have i2 : 1 / (q2.den : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk2
  have a1 := abs_lt.mp b1
  have a2 := abs_lt.mp b2
  have hden : q1.den = q2.den := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hd : (q1.den : ℝ) + 1 ≤ q2.den := by exact_mod_cast hlt
      have : (q2.den : ℝ) * ξ - q1.den * ξ ≥ ξ := by nlinarith
      linarith
    · have hd : (q2.den : ℝ) + 1 ≤ q1.den := by exact_mod_cast hlt
      have : (q1.den : ℝ) * ξ - q2.den * ξ ≥ ξ := by nlinarith
      linarith
  exact Rat.ext heq hden

end MSE604121

theorem OMA.solution : type_of% @OMA.S_mse_604121.main := by
  intro c hc
  obtain ⟨L, hL⟩ := exists_nat_gt ((Real.pi + 1) / c)
  have hpi3 := Real.pi_gt_three
  have hLpos : (0 : ℝ) < L := lt_trans (by positivity) hL
  have hL0 : L ≠ 0 := by
    rintro rfl
    simp at hLpos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL0
  have hirr : Irrational ((L : ℝ) * Real.pi) := irrational_pi.natCast_mul hL0
  have hξ3 : 3 ≤ (L : ℝ) * Real.pi := by nlinarith
  refine ⟨L, ?_⟩
  have hA := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hirr
  have himg : ((fun q : ℚ => ((q.num : ℚ) / L)) ''
      {q : ℚ | |(L : ℝ) * Real.pi - q| < 1 / (q.den : ℝ) ^ 2}).Infinite := by
    apply hA.image
    intro q1 h1 q2 h2 heq
    apply MSE604121.num_inj _ hξ3 h1 h2
    simp only at heq
    have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL0
    have h := (div_left_inj' hLq).mp heq
    exact_mod_cast h
  apply himg.mono
  rintro r ⟨q, hq, rfl⟩
  simp only [Set.mem_ofPred_eq] at hq ⊢
  constructor
  · have e : (q.num : ℚ) / L = Rat.divInt q.num (L : ℤ) := by
      rw [Rat.divInt_eq_div]; push_cast; rfl
    have hd := Rat.den_dvd q.num (L : ℤ)
    rw [← e] at hd
    have := Int.le_of_dvd (by exact_mod_cast Nat.pos_of_ne_zero hL0) hd
    exact_mod_cast this
  · rw [Rat.cast_def] at hq
    have hk : 0 < q.den := q.pos
    have hb := MSE604121.approx_bound _ q.num q.den hk hq
    have hkR : (1 : ℝ) ≤ q.den := by exact_mod_cast hk
    have hcast : (((q.num : ℚ) / L : ℚ) : ℝ) = (q.num : ℝ) / L := by push_cast; ring
    rw [hcast]
    have hr : (q.num : ℝ) / L - ((q.den : ℤ) : ℝ) * Real.pi =
        -(((q.den : ℝ) * ((L : ℝ) * Real.pi) - q.num) / L) := by
      push_cast
      field_simp
      ring
    have hdiff : |(q.num : ℝ) / L - ((q.den : ℤ) : ℝ) * Real.pi| ≤ 1 / (q.den * L) := by
      rw [hr, abs_neg, abs_div, abs_of_pos hLpos]
      have : 1 / ((q.den : ℝ) * L) = (1 / q.den) / L := by field_simp
      rw [this]
      exact div_le_div_of_nonneg_right hb.le hLpos.le
    have hsin : |Real.sin ((q.num : ℝ) / L)| ≤ 1 / (q.den * L) := by
      have e2 : |Real.sin ((q.num : ℝ) / L)| =
          |Real.sin ((q.num : ℝ) / L - ((q.den : ℤ) : ℝ) * Real.pi)| := by
        rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [e2]
      exact le_trans Real.abs_sin_le_abs hdiff
    have hkL : (1 : ℝ) ≤ q.den * L := by nlinarith
    have h1kL : 1 / ((q.den : ℝ) * L) ≤ 1 := by rw [div_le_one (by linarith)]; exact hkL
    have habs : |(q.num : ℝ) / L| ≤ q.den * Real.pi + 1 := by
      have t := abs_sub_abs_le_abs_sub ((q.num : ℝ) / L) (((q.den : ℤ) : ℝ) * Real.pi)
      have t2 : |((q.den : ℤ) : ℝ) * Real.pi| = q.den * Real.pi := by
        push_cast
        rw [abs_of_nonneg (by positivity)]
      rw [t2] at t
      linarith
    have hpos : (0 : ℝ) < q.den := by linarith
    calc |(q.num : ℝ) / L * Real.sin ((q.num : ℝ) / L)|
        = |(q.num : ℝ) / L| * |Real.sin ((q.num : ℝ) / L)| := abs_mul _ _
      _ ≤ (q.den * Real.pi + 1) * (1 / (q.den * L)) :=
          mul_le_mul habs hsin (abs_nonneg _) (by positivity)
      _ = (Real.pi + 1 / q.den) / L := by field_simp
      _ ≤ (Real.pi + 1) / L := by
          have : 1 / (q.den : ℝ) ≤ 1 := by rw [div_le_one hpos]; exact hkR
          gcongr
      _ < c := by
          rw [div_lt_iff₀ hLpos]
          rw [div_lt_iff₀ hc] at hL
          linarith

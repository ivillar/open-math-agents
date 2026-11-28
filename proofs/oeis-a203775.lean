import OMAStatements.S_oeis_a203775

-- Problem: A203775: square root of v(2n+1)/(2v(2n)), where v = A203773.
-- Upstream: formal-conjectures statements/oeis-a203775.lean:0 (declaration OMA.S_oeis_a203775.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Both sides equal Q(n) = Product_{k=0..n-1} (k^2 + n^2).
Left side: v(2n+1) = v(2n) * Product_{i=1..2n} (floor(i/2)^2 + n^2), and pairing i = 2k, 2k+1
gives Product_{i=1..2n} g(floor(i/2)) * g(0) = Q(n)^2 * g(n) with g(k) = k^2 + n^2, so the
quotient v(2n+1)/(2 v(2n)) is Q(n)^2.
Right side: with w = n*i, Gamma(w + n) = Product_{j<n} (w + j) * Gamma(w) and likewise for -w;
(j + w)(j - w) = j^2 + n^2; and by the reflection formula and Gamma(1 - w) = -w Gamma(-w),
Gamma(w) Gamma(-w) * sinh(n Pi) * n = Pi, using sin(Pi n i) = sinh(Pi n) i. -/

namespace A203775Aux

open OMA.S_oeis_a203775

theorem pair (g : ℕ → ℝ) (N : ℕ) :
    (∏ i ∈ Finset.Icc 1 (2 * N), g (i / 2)) * g 0 = (∏ k ∈ Finset.range N, g k) ^ 2 * g N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), show (2 * N + 1) / 2 = N by omega,
      show (2 * N + 1 + 1) / 2 = N + 1 by omega, Finset.prod_range_succ]
    linear_combination (g N * g (N + 1)) * ih

theorem v_pos (m : ℕ) : 0 < v m := by
  unfold v
  apply Finset.prod_pos
  intro j _
  apply Finset.prod_pos
  intro i hi
  rw [Finset.mem_Ico] at hi
  have h1 : 1 ≤ j / 2 := by omega
  exact Nat.lt_of_lt_of_le (pow_pos h1 2) (Nat.le_add_left _ _)

theorem v_succ (n : ℕ) :
    v (2 * n + 1) = v (2 * n) * ∏ i ∈ Finset.Icc 1 (2 * n), ((i / 2) ^ 2 + n ^ 2) := by
  unfold v
  rw [Finset.prod_Icc_succ_top (by omega)]
  congr 1
  have e : Finset.Ico 1 (2 * n + 1) = Finset.Icc 1 (2 * n) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [e, show (2 * n + 1) / 2 = n by omega]

theorem a_eq (n : ℕ) (hn : 1 ≤ n) :
    a n = ∏ k ∈ Finset.range n, ((k : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ k ∈ Finset.range n, ((k : ℝ) ^ 2 + (n : ℝ) ^ 2) := ⟨_, rfl⟩
  rw [← hP]
  have hp : (∏ i ∈ Finset.Icc 1 (2 * n), (((i / 2 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
      (((0 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2) =
      (∏ k ∈ Finset.range n, ((k : ℝ) ^ 2 + (n : ℝ) ^ 2)) ^ 2 * ((n : ℝ) ^ 2 + (n : ℝ) ^ 2) :=
    pair (fun k => (k : ℝ) ^ 2 + (n : ℝ) ^ 2) n
  rw [← hP] at hp
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hv0 : (v (2 * n) : ℝ) ≠ 0 := by exact_mod_cast (v_pos (2 * n)).ne'
  have hvs : (v (2 * n + 1) : ℝ) =
      (v (2 * n) : ℝ) * ∏ i ∈ Finset.Icc 1 (2 * n), (((i / 2 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
    have := v_succ n
    exact_mod_cast this
  have hprod : ∏ i ∈ Finset.Icc 1 (2 * n), (((i / 2 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2) = 2 * P ^ 2 := by
    have h2 : (((0 : ℕ) : ℝ) ^ 2 + (n : ℝ) ^ 2) = (n : ℝ) ^ 2 := by simp
    rw [h2] at hp
    apply mul_right_cancel₀ (pow_ne_zero 2 hn0)
    rw [hp]
    ring
  have hP0 : 0 ≤ P := by
    rw [hP]
    apply Finset.prod_nonneg
    intro k _
    positivity
  have hq : (v (2 * n) : ℝ) * (2 * P ^ 2) / (2 * (v (2 * n) : ℝ)) = P ^ 2 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hv0)]
    ring
  unfold a
  rw [hvs, hprod, hq]
  exact Real.sqrt_sq hP0

theorem gamma_shift (z : ℂ) (hz : ∀ j : ℕ, z + j ≠ 0) (k : ℕ) :
    Complex.Gamma (z + k) = (∏ j ∈ Finset.range k, (z + j)) * Complex.Gamma z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z + ((k + 1 : ℕ) : ℂ) = (z + k) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ (hz k), ih, Finset.prod_range_succ]
    ring

end A203775Aux

open A203775Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a203775.main := by
  intro n hn
  rw [a_eq n hn]
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (n : ℂ) * Complex.I := ⟨_, rfl⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have him : ∀ (j : ℕ) (c : ℂ), c.im ≠ 0 → c + j ≠ 0 := by
    intro j c hc h
    apply hc
    have := congrArg Complex.im h
    simpa using this
  have hwim : w.im = n := by simp [hw]
  have hz1 : ∀ j : ℕ, w + j ≠ 0 := fun j => him j w (by rw [hwim]; exact hn0)
  have hz2 : ∀ j : ℕ, -w + j ≠ 0 := fun j => him j (-w) (by rw [Complex.neg_im, hwim]; exact neg_ne_zero.mpr hn0)
  have hw0 : -w ≠ 0 := by simpa using hz2 0
  have e1 : (1 - Complex.I) * (n : ℂ) = -w + n := by rw [hw]; ring
  have e2 : (1 + Complex.I) * (n : ℂ) = w + n := by rw [hw]; ring
  rw [e1, e2, gamma_shift (-w) hz2 n, gamma_shift w hz1 n]
  -- the reflection formula
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (Real.pi * w) = Complex.sinh ((n : ℂ) * Real.pi) * Complex.I := by
    rw [show (Real.pi : ℂ) * w = ((n : ℂ) * Real.pi) * Complex.I by rw [hw]; ring, Complex.sin_mul_I]
  have hsh : Complex.sinh ((n : ℂ) * Real.pi) ≠ 0 := by
    rw [show ((n : ℂ) * Real.pi) = (((n : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sinh]
    exact_mod_cast Real.sinh_ne_zero.mpr (mul_ne_zero hn0 Real.pi_ne_zero)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1w : (1 : ℂ) - w = -w + 1 := by ring
  rw [hsin, h1w, Complex.Gamma_add_one _ hw0] at hrefl
  have hGG : Complex.Gamma w * Complex.Gamma (-w) * (Complex.sinh ((n : ℂ) * Real.pi) * n) =
      Real.pi := by
    have h := hrefl
    rw [eq_div_iff (mul_ne_zero hsh Complex.I_ne_zero)] at h
    linear_combination h +
      (Complex.Gamma w * Complex.Gamma (-w) * Complex.sinh ((n : ℂ) * Real.pi) * Complex.I) * hw +
      (Complex.Gamma w * Complex.Gamma (-w) * Complex.sinh ((n : ℂ) * Real.pi) * (n : ℂ)) *
        Complex.I_sq
  have hQ : ((∏ k ∈ Finset.range n, ((k : ℝ) ^ 2 + (n : ℝ) ^ 2) : ℝ) : ℂ) =
      (∏ j ∈ Finset.range n, (-w + j)) * ∏ j ∈ Finset.range n, (w + j) := by
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [hw]
    linear_combination ((n : ℂ) ^ 2) * Complex.I_sq
  rw [eq_div_iff hpi]
  linear_combination (Real.pi : ℂ) * hQ -
    (∏ j ∈ Finset.range n, (-w + j)) * (∏ j ∈ Finset.range n, (w + j)) * hGG

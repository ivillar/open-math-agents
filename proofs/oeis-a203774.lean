import OMAStatements.S_oeis_a203774

-- Problem: oeis-a203774, Yanev's gamma-function formula for sqrt(v(2n)/v(2n-1)), v = A203773.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- v(2n) / v(2n-1) is the last factor prod_{j=1..2n-1} (floor(j/2)^2 + n^2) = n^2 * P^2 with
-- P = prod_{m=1..n-1} (m^2 + n^2), so a(n) = n * P. With w = i*n, the functional equation gives
-- Gamma(n - w) * Gamma(n + w) = Gamma(-w) * Gamma(w) * prod_{k<n} (k^2 + n^2), and the reflection
-- formula with sin(i*pi*n) = i*sinh(pi*n) gives Gamma(-w) * Gamma(w) = pi / (n * sinh(n*pi)).

namespace A203774Aux

open OMA.S_oeis_a203774

theorem prod_half (c N : ℕ) :
    ∏ j ∈ Finset.Icc 1 (2 * N + 1), ((j / 2) ^ 2 + c) =
      c * (∏ i ∈ Finset.range N, ((i + 1) ^ 2 + c)) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = (2 * N + 1 + 1) + 1 by ring,
      Finset.prod_Icc_succ_top (show 1 ≤ 2 * N + 1 + 1 + 1 by omega),
      Finset.prod_Icc_succ_top (show 1 ≤ 2 * N + 1 + 1 by omega), ih, Finset.prod_range_succ]
    have h1 : (2 * N + 1 + 1) / 2 = N + 1 := by omega
    have h2 : (2 * N + 1 + 1 + 1) / 2 = N + 1 := by omega
    rw [h1, h2]
    ring

theorem v_step (N : ℕ) :
    v (2 * N + 2) = v (2 * N + 1) * ∏ j ∈ Finset.Icc 1 (2 * N + 1), ((j / 2) ^ 2 + (N + 1) ^ 2) := by
  unfold v
  rw [show 2 * N + 2 = (2 * N + 1) + 1 by ring,
    Finset.prod_Icc_succ_top (show 2 ≤ 2 * N + 1 + 1 by omega)]
  congr 1
  have e1 : 2 * N + 1 + 1 - 1 = 2 * N + 1 := by omega
  have e2 : (2 * N + 1 + 1) / 2 = N + 1 := by omega
  simp only [e1, e2]

theorem v_pos (m : ℕ) : 0 < v m := by
  unfold v
  apply Finset.prod_pos
  intro k hk
  apply Finset.prod_pos
  intro j _
  have hk' := (Finset.mem_Icc.mp hk).1
  have : 1 ≤ k / 2 := by omega
  exact lt_of_lt_of_le (pow_pos this 2) (Nat.le_add_left _ _)

theorem a_eq (N : ℕ) :
    a (N + 1) = (((N + 1) * ∏ i ∈ Finset.range N, ((i + 1) ^ 2 + (N + 1) ^ 2) : ℕ) : ℝ) := by
  unfold a
  have h1 : 2 * (N + 1) = 2 * N + 2 := by ring
  have h2 : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
  rw [h2, h1, v_step, prod_half]
  have hp : (0 : ℝ) < v (2 * N + 1) := by exact_mod_cast v_pos _
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp.ne', ← mul_pow, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg _)]

theorem gamma_prod (w : ℂ) (hw : w.im ≠ 0) (k : ℕ) :
    Complex.Gamma (-w + k) * Complex.Gamma (w + k) =
      Complex.Gamma (-w) * Complex.Gamma w * ∏ i ∈ Finset.range k, ((i : ℂ) ^ 2 - w ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : -w + k ≠ 0 := by
      intro h; apply hw; have := congrArg Complex.im h; simpa using this
    have h2 : w + k ≠ 0 := by
      intro h; apply hw; have := congrArg Complex.im h; simpa using this
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, Complex.Gamma_add_one _ h1,
      Complex.Gamma_add_one _ h2, Finset.prod_range_succ]
    calc (-w + k) * Complex.Gamma (-w + k) * ((w + k) * Complex.Gamma (w + k))
        = ((-w + k) * (w + k)) * (Complex.Gamma (-w + k) * Complex.Gamma (w + k)) := by ring
      _ = _ := by rw [ih]; ring

theorem sinh_ne (n : ℕ) (hn : 0 < n) : Complex.sinh ((n : ℂ) * (Real.pi : ℂ)) ≠ 0 := by
  rw [show ((n : ℂ) * (Real.pi : ℂ)) = (((n : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sinh]
  have : 0 < Real.sinh ((n : ℝ) * Real.pi) :=
    Real.sinh_pos_iff.mpr (mul_pos (by exact_mod_cast hn) Real.pi_pos)
  exact_mod_cast this.ne'

theorem gamma_refl (n : ℕ) (hn : 0 < n) :
    Complex.Gamma (-(Complex.I * n)) * Complex.Gamma (Complex.I * n) *
      ((n : ℂ) * Complex.sinh ((n : ℂ) * (Real.pi : ℂ))) = (Real.pi : ℂ) := by
  have hw : Complex.I * n ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn.ne')
  have h := Complex.Gamma_mul_Gamma_one_sub (Complex.I * n)
  have h1 : Complex.Gamma (1 - Complex.I * n) =
      -(Complex.I * n) * Complex.Gamma (-(Complex.I * n)) := by
    rw [show (1 : ℂ) - Complex.I * n = -(Complex.I * n) + 1 by ring,
      Complex.Gamma_add_one _ (neg_ne_zero.mpr hw)]
  have hs : Complex.sin (Real.pi * (Complex.I * n)) =
      Complex.sinh ((n : ℂ) * (Real.pi : ℂ)) * Complex.I := by
    rw [show (Real.pi : ℂ) * (Complex.I * n) = ((n : ℂ) * Real.pi) * Complex.I by ring,
      Complex.sin_mul_I]
  rw [h1, hs, eq_div_iff (mul_ne_zero (sinh_ne n hn) Complex.I_ne_zero)] at h
  linear_combination h + (Complex.Gamma (-(Complex.I * n)) * Complex.Gamma (Complex.I * n) *
    (n : ℂ) * Complex.sinh ((n : ℂ) * (Real.pi : ℂ))) * Complex.I_sq

theorem main' (n : ℕ) (hn : 1 ≤ n) :
    ((a n : ℝ) : ℂ) = Complex.Gamma ((1 - Complex.I) * (n : ℂ)) *
      Complex.Gamma ((1 + Complex.I) * (n : ℂ)) *
      Complex.sinh ((n : ℂ) * (Real.pi : ℂ)) / (Real.pi : ℂ) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have e1 : (1 - Complex.I) * ((N + 1 : ℕ) : ℂ) = -(Complex.I * ((N + 1 : ℕ) : ℂ)) +
      ((N + 1 : ℕ) : ℂ) := by ring
  have e2 : (1 + Complex.I) * ((N + 1 : ℕ) : ℂ) = Complex.I * ((N + 1 : ℕ) : ℂ) +
      ((N + 1 : ℕ) : ℂ) := by ring
  have him : (Complex.I * ((N + 1 : ℕ) : ℂ)).im ≠ 0 := by
    simp <;> positivity
  have hR := gamma_refl (N + 1) (by omega)
  have hs := sinh_ne (N + 1) (by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hN : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  have hP : ∏ i ∈ Finset.range (N + 1), ((i : ℂ) ^ 2 - (Complex.I * ((N + 1 : ℕ) : ℂ)) ^ 2) =
      (∏ i ∈ Finset.range N, (((i : ℂ) + 1) ^ 2 + ((N : ℂ) + 1) ^ 2)) *
        ((N + 1 : ℕ) : ℂ) ^ 2 := by
    rw [Finset.prod_range_succ']
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      push_cast
      linear_combination (-((N : ℂ) + 1) ^ 2) * Complex.I_sq
    · push_cast
      linear_combination (-((N : ℂ) + 1) ^ 2) * Complex.I_sq
  rw [a_eq N, e1, e2, gamma_prod _ him (N + 1), hP, eq_div_iff hpi]
  push_cast at hR ⊢
  linear_combination (-(((N : ℂ) + 1) *
    ∏ i ∈ Finset.range N, (((i : ℂ) + 1) ^ 2 + ((N : ℂ) + 1) ^ 2))) * hR

end A203774Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a203774.main :=
  fun n hn => A203774Aux.main' n hn

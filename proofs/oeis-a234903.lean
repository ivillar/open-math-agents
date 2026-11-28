import OMAStatements.S_oeis_a234903

-- Problem: oeis-a234903, Stephan's generating function for the length of the half-circle curve on
-- the center points 1, 3, 2.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- The centers repeat with period 3 and the starting points with period 6, so the radii are
-- 1, 3, 4, 3, 1, 0 repeating. Counting gives that the i-th half circle of nonzero radius is number
-- (i mod 5) + 6 (i div 5), so the nonzero radii are 1, 3, 4, 3, 1 repeating, and a(n+5) = a(n) + 24.
-- With a(0..5) = 0, 4, 11, 13, 20, 24 this is the generating function identity.

namespace A234903Aux

open OMA.S_oeis_a234903 PowerSeries

theorem ctr3 (k : ℕ) : ctr place (k + 3) = ctr place k := by
  unfold ctr
  congr 1
  exact Fin.ext (by show (k + 3) % 3 = k % 3; omega)

theorem start6 (k : ℕ) : start (ctr place) 2 (k + 6) = start (ctr place) 2 k := by
  have e : start (ctr place) 2 (k + 6) = 2 * ctr place (k + 5) - (2 * ctr place (k + 4) -
      (2 * ctr place (k + 3) - (2 * ctr place (k + 2) - (2 * ctr place (k + 1) -
        (2 * ctr place k - start (ctr place) 2 k))))) := rfl
  rw [e, show k + 5 = (k + 2) + 3 from rfl, show k + 4 = (k + 1) + 3 from rfl, ctr3 (k + 2),
    ctr3 (k + 1), ctr3 k]
  ring

theorem radius6 (k : ℕ) : radius (k + 6) = radius k := by
  unfold radius
  rw [start6, show k + 6 = (k + 3) + 3 from rfl, ctr3, ctr3]

theorem radius_add (k t : ℕ) : radius (k + 6 * t) = radius k := by
  induction t with
  | zero => rfl
  | succ t ih => rw [show k + 6 * (t + 1) = k + 6 * t + 6 by ring, radius6, ih]

theorem radius_shift (r t k : ℕ) : radius (r + 6 * t + k) = radius (r + k) := by
  rw [show r + 6 * t + k = (r + k) + 6 * t by ring, radius_add]

theorem count_eq (r : ℕ) (hr : r < 5) (t : ℕ) :
    Nat.count (fun k => radius k ≠ 0) (r + 6 * t) = r + 5 * t := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    interval_cases r <;> decide
  | succ t ih =>
    rw [show r + 6 * (t + 1) = r + 6 * t + 6 by ring, Nat.count_add, ih]
    simp only [radius_shift]
    have h : Nat.count (fun k => radius (r + k) ≠ 0) 6 = 5 := by
      interval_cases r <;> decide
    rw [h]
    ring

theorem nz_eq (r : ℕ) (hr : r < 5) (t : ℕ) : nz (r + 5 * t) = r + 6 * t := by
  have hp : radius (r + 6 * t) ≠ 0 := by
    rw [radius_add]
    interval_cases r <;> decide
  have h := Nat.nth_count (p := fun k => radius k ≠ 0) hp
  rw [count_eq r hr t] at h
  exact h

theorem rho_eq (i : ℕ) : radius (nz i) = radius (i % 5) := by
  have h := nz_eq (i % 5) (Nat.mod_lt _ (by norm_num)) (i / 5)
  rw [Nat.mod_add_div i 5] at h
  rw [h, radius_add]

theorem sum10 : ∑ i ∈ Finset.range 10, radius (i % 5) = 24 := by
  first
    | decide
    | (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; decide)

theorem a_shift (n : ℕ) : a (n + 5) = a n + 24 := by
  unfold a
  rw [show 2 * (n + 5) = 10 + 2 * n by ring, Finset.sum_range_add]
  simp only [rho_eq]
  have h : ∀ i, (10 + i) % 5 = i % 5 := by intro i; omega
  simp only [h, sum10]
  ring

theorem a_small : a 0 = 0 ∧ a 1 = 4 ∧ a 2 = 11 ∧ a 3 = 13 ∧ a 4 = 20 ∧ a 5 = 24 := by
  unfold a
  simp only [rho_eq]
  first
    | decide
    | (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; decide)

theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X ^ 5)) =
      X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) := by
  set f : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hfdef
  have hf : ∀ k, f k = (a k : ℚ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp [hfdef, a_small.1]
    · simp [hfdef, Nat.pos_iff_ne_zero.mp h]
  have hL : PowerSeries.mk f * ((1 - X) * (1 - X ^ 5)) =
      PowerSeries.mk f - PowerSeries.mk f * X ^ 1 - PowerSeries.mk f * X ^ 5 + PowerSeries.mk f * X ^ 6 := by
    ring
  have hR : (X : ℚ⟦X⟧) * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) =
      C 4 * X ^ 1 + C 7 * X ^ 2 + C 2 * X ^ 3 + C 7 * X ^ 4 + C 4 * X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mul_X_pow', coeff_mk, hf]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a_small
  by_cases hn : 6 ≤ n
  · have e1 : a n = a (n - 5) + 24 := by
      have := a_shift (n - 5)
      rwa [show n - 5 + 5 = n by omega] at this
    have e2 : a (n - 1) = a (n - 6) + 24 := by
      have := a_shift (n - 6)
      rwa [show n - 6 + 5 = n - 1 by omega] at this
    have g1 : 1 ≤ n := by omega
    have g5 : 5 ≤ n := by omega
    have n1 : n ≠ 1 := by omega
    have n2 : n ≠ 2 := by omega
    have n3 : n ≠ 3 := by omega
    have n4 : n ≠ 4 := by omega
    have n5 : n ≠ 5 := by omega
    simp only [hn, g1, g5, n1, n2, n3, n4, n5, ↓reduceIte, e1, e2]
    push_cast
    ring
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5] <;> norm_num

end A234903Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a234903.main := A234903Aux.gf

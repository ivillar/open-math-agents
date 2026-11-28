import OMAStatements.S_oeis_a236327

-- Problem: oeis-a236327, closing of the 5-point half-circle curves, Barker's recurrence and g.f.,
-- and Fried's formula for the curve on 1, 2, 3, 4, 5.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Any center sequence of period 5 gives starting points of period 10: ten reflection steps add twice
-- an alternating sum of ten consecutive centers, in which every center occurs once with each sign.
-- So every form closes up with period 10. For the form 1, 2, 3, 4, 5 starting at 0 the radii are
-- 1, 0, 1, 0, 1, 5, 6, 5, 6, 5 repeating; counting the nonzero ones gives the i-th nonzero radius in
-- terms of i mod 8, the nonzero radii repeat with period 8 and sum 30 per period, so
-- a(n+4) = a(n) + 30. With a(0..4) = 0, 2, 8, 19, 30 this gives the recurrence, the g.f. and the
-- closed formula.

namespace A236327Aux

open OMA.S_oeis_a236327 PowerSeries

theorem ctr5 (p : Fin 5 → ℤ) (k : ℕ) : ctr p (k + 5) = ctr p k := by
  unfold ctr
  congr 1
  exact Fin.ext (by show (k + 5) % 5 = k % 5; omega)

theorem ctr10 (p : Fin 5 → ℤ) (k : ℕ) : ctr p (k + 10) = ctr p k := by
  unfold ctr
  congr 1
  exact Fin.ext (by show (k + 10) % 5 = k % 5; omega)

theorem start10 (c : ℕ → ℤ) (s : ℤ) (hc : ∀ k, c (k + 5) = c k) (k : ℕ) :
    start c s (k + 10) = start c s k := by
  have e : start c s (k + 10) = 2 * c (k + 9) - (2 * c (k + 8) - (2 * c (k + 7) - (2 * c (k + 6) -
      (2 * c (k + 5) - (2 * c (k + 4) - (2 * c (k + 3) - (2 * c (k + 2) - (2 * c (k + 1) -
        (2 * c k - start c s k))))))))) := rfl
  rw [e, show k + 9 = (k + 4) + 5 from rfl, show k + 8 = (k + 3) + 5 from rfl,
    show k + 7 = (k + 2) + 5 from rfl, show k + 6 = (k + 1) + 5 from rfl,
    hc (k + 4), hc (k + 3), hc (k + 2), hc (k + 1), hc k]
  ring

theorem closes : ∀ σ : Equiv.Perm (Fin 5), ∀ s : ℤ, s = form σ 0 + 1 ∨ s = form σ 0 - 1 →
      ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ,
        start (ctr (form σ)) s (k + p) = start (ctr (form σ)) s k ∧
          ctr (form σ) (k + p) = ctr (form σ) k ∧ (k + p) % 2 = k % 2 := by
  intro σ s _
  exact ⟨10, by norm_num, fun k =>
    ⟨start10 _ _ (ctr5 (form σ)) k, ctr10 (form σ) k, by omega⟩⟩

theorem radius10 (k : ℕ) : radius (k + 10) = radius k := by
  unfold radius
  rw [start10 _ _ (ctr5 place) k, ctr10]

theorem radius_add (k t : ℕ) : radius (k + 10 * t) = radius k := by
  induction t with
  | zero => rfl
  | succ t ih => rw [show k + 10 * (t + 1) = k + 10 * t + 10 by ring, radius10, ih]

theorem radius_shift (j t k : ℕ) : radius (j + 10 * t + k) = radius (j + k) := by
  rw [show j + 10 * t + k = (j + k) + 10 * t by ring, radius_add]

theorem count_eq (j : ℕ) (hj : j < 10) (t : ℕ) :
    Nat.count (fun k => radius k ≠ 0) (j + 10 * t) =
      Nat.count (fun k => radius k ≠ 0) j + 8 * t := by
  induction t with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ t ih =>
    rw [show j + 10 * (t + 1) = j + 10 * t + 10 by ring, Nat.count_add, ih]
    simp only [radius_shift]
    have h : Nat.count (fun k => radius (j + k) ≠ 0) 10 = 8 := by
      interval_cases j <;> decide
    rw [h]
    ring

/-- The position, within a period of 10, of the r-th half circle of nonzero radius (r < 8). -/
def idx (r : ℕ) : ℕ := if r = 0 then 0 else if r = 1 then 2 else if r = 2 then 4 else r + 2

theorem idx_spec (r : ℕ) (hr : r < 8) :
    radius (idx r) ≠ 0 ∧ Nat.count (fun k => radius k ≠ 0) (idx r) = r ∧ idx r < 10 := by
  interval_cases r <;> decide

theorem nz_eq (r : ℕ) (hr : r < 8) (t : ℕ) : nz (r + 8 * t) = idx r + 10 * t := by
  obtain ⟨h1, h2, h3⟩ := idx_spec r hr
  have hp : radius (idx r + 10 * t) ≠ 0 := by
    rw [radius_add]
    exact h1
  have h := Nat.nth_count (p := fun k => radius k ≠ 0) hp
  rw [count_eq (idx r) h3 t, h2] at h
  exact h

theorem rho_eq (i : ℕ) : radius (nz i) = radius (idx (i % 8)) := by
  have h := nz_eq (i % 8) (Nat.mod_lt _ (by norm_num)) (i / 8)
  rw [Nat.mod_add_div i 8] at h
  rw [h, radius_add]

theorem sum8 : ∑ i ∈ Finset.range 8, radius (idx (i % 8)) = 30 := by
  first
    | decide
    | (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; decide)

theorem a_shift (n : ℕ) : a (n + 4) = a n + 30 := by
  unfold a
  rw [show 2 * (n + 4) = 8 + 2 * n by ring, Finset.sum_range_add]
  simp only [rho_eq]
  have h : ∀ i, (8 + i) % 8 = i % 8 := by intro i; omega
  simp only [h, sum8]
  ring

theorem a_small : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 8 ∧ a 3 = 19 ∧ a 4 = 30 := by
  unfold a
  simp only [rho_eq]
  first
    | decide
    | (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; decide)

theorem recur : ∀ n : ℕ, 6 ≤ n → a n = a (n - 1) + a (n - 4) - a (n - 5) := by
  intro n hn
  have e1 := a_shift (n - 4)
  have e2 := a_shift (n - 5)
  rw [show n - 4 + 4 = n by omega] at e1
  rw [show n - 5 + 4 = n - 1 by omega] at e2
  rw [e1, e2]
  ring

theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 1)) =
      X * (11 * X ^ 3 + 11 * X ^ 2 + 6 * X + 2) := by
  set f : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hfdef
  have hf : ∀ k, f k = (a k : ℚ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp [hfdef, a_small.1]
    · simp [hfdef, Nat.pos_iff_ne_zero.mp h]
  have hL : PowerSeries.mk f * ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 1)) =
      PowerSeries.mk f - PowerSeries.mk f * X ^ 1 - PowerSeries.mk f * X ^ 4 + PowerSeries.mk f * X ^ 5 := by
    ring
  have hR : (X : ℚ⟦X⟧) * (11 * X ^ 3 + 11 * X ^ 2 + 6 * X + 2) =
      C 2 * X ^ 1 + C 6 * X ^ 2 + C 11 * X ^ 3 + C 11 * X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mul_X_pow', coeff_mk, hf]
  obtain ⟨h0, h1, h2, h3, h4⟩ := a_small
  by_cases hn : 5 ≤ n
  · have e1 : a n = a (n - 4) + 30 := by
      have := a_shift (n - 4)
      rwa [show n - 4 + 4 = n by omega] at this
    have e2 : a (n - 1) = a (n - 5) + 30 := by
      have := a_shift (n - 5)
      rwa [show n - 5 + 4 = n - 1 by omega] at this
    have g1 : 1 ≤ n := by omega
    have g4 : 4 ≤ n := by omega
    have n1 : n ≠ 1 := by omega
    have n2 : n ≠ 2 := by omega
    have n3 : n ≠ 3 := by omega
    have n4 : n ≠ 4 := by omega
    simp only [hn, g1, g4, n1, n2, n3, n4, ↓reduceIte, e1, e2]
    push_cast
    ring
  · interval_cases n <;> simp [h0, h1, h2, h3, h4] <;> norm_num

theorem fried_all (n : ℕ) :
    a n = 2 * (n : ℤ) + 9 * ((n / 4 : ℕ) : ℤ) + 9 * (((n + 1) / 4 : ℕ) : ℤ) +
      4 * (((n + 2) / 4 : ℕ) : ℤ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := a_small
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 4 ≤ n
    · have e := a_shift (n - 4)
      rw [show n - 4 + 4 = n by omega] at e
      have := ih (n - 4) (by omega)
      omega
    · interval_cases n <;> simp [h0, h1, h2, h3] <;> omega

theorem fried : ∀ n : ℕ, 1 ≤ n →
    a n = 2 * (n : ℤ) + 9 * ((n / 4 : ℕ) : ℤ) + 9 * (((n + 1) / 4 : ℕ) : ℤ) +
      4 * (((n + 2) / 4 : ℕ) : ℤ) := fun n _ => fried_all n

end A236327Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a236327.main :=
  ⟨A236327Aux.closes, A236327Aux.recur, A236327Aux.gf, A236327Aux.fried⟩

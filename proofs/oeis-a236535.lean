import OMAStatements.S_oeis_a236535

-- Problem: oeis-a236535, closing of the 3-point half-circle curves and Barker's recurrence and
-- g.f. for the curve on the center points 2, 3, 1.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Any center sequence of period 3 gives starting points of period 6: six reflection steps add twice
-- an alternating sum of six consecutive centers, in which every center occurs once with each sign.
-- So every form closes up with period 6. For the form 2, 3, 1 starting at 4 the radii repeat with
-- period 6 and the first six sum to 8, so a(n+3) = a(n) + 8. With a(0..3) = 0, 2, 5, 8 this gives
-- the recurrence and the generating function.

namespace A236535Aux

open OMA.S_oeis_a236535 PowerSeries

theorem ctr3 (p : Fin 3 → ℤ) (k : ℕ) : ctr p (k + 3) = ctr p k := by
  unfold ctr
  congr 1
  exact Fin.ext (by show (k + 3) % 3 = k % 3; omega)

theorem ctr6 (p : Fin 3 → ℤ) (k : ℕ) : ctr p (k + 6) = ctr p k := by
  unfold ctr
  congr 1
  exact Fin.ext (by show (k + 6) % 3 = k % 3; omega)

theorem start6 (c : ℕ → ℤ) (s : ℤ) (hc : ∀ k, c (k + 3) = c k) (k : ℕ) :
    start c s (k + 6) = start c s k := by
  have e : start c s (k + 6) = 2 * c (k + 5) - (2 * c (k + 4) -
      (2 * c (k + 3) - (2 * c (k + 2) - (2 * c (k + 1) -
        (2 * c k - start c s k))))) := rfl
  rw [e, show k + 5 = (k + 2) + 3 from rfl, show k + 4 = (k + 1) + 3 from rfl,
    hc (k + 2), hc (k + 1), hc k]
  ring

theorem closes : ∀ σ : Equiv.Perm (Fin 3), ∀ s : ℤ, s = form σ 0 + 1 ∨ s = form σ 0 - 1 →
      ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ,
        start (ctr (form σ)) s (k + p) = start (ctr (form σ)) s k ∧
          ctr (form σ) (k + p) = ctr (form σ) k ∧ (k + p) % 2 = k % 2 := by
  intro σ s _
  exact ⟨6, by norm_num, fun k =>
    ⟨start6 _ _ (ctr3 (form σ)) k, ctr6 (form σ) k, by omega⟩⟩

theorem radius6 (k : ℕ) : radius (k + 6) = radius k := by
  unfold radius
  rw [start6 _ _ (ctr3 place) k, ctr6]

theorem sum6 : ∑ k ∈ Finset.range 6, radius k = 8 := by
  first
    | decide
    | (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; decide)

theorem a_shift (n : ℕ) : a (n + 3) = a n + 8 := by
  unfold a
  rw [show 2 * (n + 3) = 6 + 2 * n by ring, Finset.sum_range_add, sum6]
  have h : ∀ k, radius (6 + k) = radius k := by
    intro k
    rw [show 6 + k = k + 6 by ring, radius6]
  simp only [h]
  ring

theorem a_small : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 8 := by
  unfold a
  first
    | decide
    | (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; decide)

theorem recur : ∀ n : ℕ, 5 ≤ n → a n = a (n - 1) + a (n - 3) - a (n - 4) := by
  intro n hn
  have e1 := a_shift (n - 3)
  have e2 := a_shift (n - 4)
  rw [show n - 3 + 3 = n by omega] at e1
  rw [show n - 4 + 3 = n - 1 by omega] at e2
  rw [e1, e2]
  ring

theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) ^ 2 * (X ^ 2 + X + 1)) =
      X * (3 * X ^ 2 + 3 * X + 2) := by
  set f : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hfdef
  have hf : ∀ k, f k = (a k : ℚ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp [hfdef, a_small.1]
    · simp [hfdef, Nat.pos_iff_ne_zero.mp h]
  have hL : PowerSeries.mk f * ((X - 1) ^ 2 * (X ^ 2 + X + 1)) =
      PowerSeries.mk f - PowerSeries.mk f * X ^ 1 - PowerSeries.mk f * X ^ 3 + PowerSeries.mk f * X ^ 4 := by
    ring
  have hR : (X : ℚ⟦X⟧) * (3 * X ^ 2 + 3 * X + 2) =
      C 2 * X ^ 1 + C 3 * X ^ 2 + C 3 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mul_X_pow', coeff_mk, hf]
  obtain ⟨h0, h1, h2, h3⟩ := a_small
  by_cases hn : 4 ≤ n
  · have e1 : a n = a (n - 3) + 8 := by
      have := a_shift (n - 3)
      rwa [show n - 3 + 3 = n by omega] at this
    have e2 : a (n - 1) = a (n - 4) + 8 := by
      have := a_shift (n - 4)
      rwa [show n - 4 + 3 = n - 1 by omega] at this
    have g1 : 1 ≤ n := by omega
    have g3 : 3 ≤ n := by omega
    have n1 : n ≠ 1 := by omega
    have n2 : n ≠ 2 := by omega
    have n3 : n ≠ 3 := by omega
    simp only [hn, g1, g3, n1, n2, n3, ↓reduceIte, e1, e2]
    push_cast
    ring
  · interval_cases n <;> simp [h0, h1, h2, h3] <;> norm_num

end A236535Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a236535.main :=
  ⟨A236535Aux.closes, A236535Aux.recur, A236535Aux.gf⟩

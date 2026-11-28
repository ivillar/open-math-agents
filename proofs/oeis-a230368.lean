import OMAStatements.S_oeis_a230368

-- Problem: oeis-a230368, the formula a(4n) = |(-4)^n - 1| and a(n) = 1 for 4 not dividing n.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- An integer d divides a Gaussian integer exactly when it divides both coordinates, so a(n) is the
-- gcd of the coordinates of (1+i)^n - 1 whenever that gcd is positive. Since (1+i)^4 = -4,
-- (1+i)^(4m+r) = (-4)^m (1+i)^r. Writing y = (-4)^m: for r = 0 the element is y - 1 (gcd |y - 1|);
-- for r = 1, 2, 3 it is (y - 1) + y i, -1 + 2y i, (-2y - 1) + 2y i, with coprime coordinates.

namespace A230368Aux

open OMA.S_oeis_a230368

theorem key (n d : ℕ) : (d : GaussianInt) ∣ (⟨1, 1⟩ : GaussianInt) ^ n - 1 ↔
    d ∣ Int.gcd (((⟨1, 1⟩ : GaussianInt) ^ n - 1).re) (((⟨1, 1⟩ : GaussianInt) ^ n - 1).im) := by
  have e : ((d : ℤ) : GaussianInt) = (d : GaussianInt) := Int.cast_natCast d
  rw [← e, Zsqrtd.intCast_dvd, Int.dvd_gcd_iff]

theorem a_of (n : ℕ)
    (h : 0 < Int.gcd (((⟨1, 1⟩ : GaussianInt) ^ n - 1).re) (((⟨1, 1⟩ : GaussianInt) ^ n - 1).im)) :
    a n = Int.gcd (((⟨1, 1⟩ : GaussianInt) ^ n - 1).re) (((⟨1, 1⟩ : GaussianInt) ^ n - 1).im) := by
  unfold a
  have hset : {d : ℕ | (d : GaussianInt) ∣ (⟨1, 1⟩ : GaussianInt) ^ n - 1} =
      {d : ℕ | d ∣ Int.gcd (((⟨1, 1⟩ : GaussianInt) ^ n - 1).re)
        (((⟨1, 1⟩ : GaussianInt) ^ n - 1).im)} := by
    ext d
    exact key n d
  rw [hset]
  apply IsGreatest.csSup_eq
  exact ⟨dvd_refl _, fun d hd => Nat.le_of_dvd h hd⟩

theorem pow4m (m : ℕ) : (⟨1, 1⟩ : GaussianInt) ^ (4 * m) = ⟨(-4) ^ m, 0⟩ := by
  rw [pow_mul]
  have h4 : (⟨1, 1⟩ : GaussianInt) ^ 4 = ⟨-4, 0⟩ := by
    first
      | decide
      | rfl
      | (ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul])
  rw [h4]
  induction m with
  | zero => first | rfl | (ext <;> simp)
  | succ m ih =>
    rw [pow_succ, ih]
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ]

theorem split (m r : ℕ) :
    (⟨1, 1⟩ : GaussianInt) ^ (4 * m + r) = ⟨(-4) ^ m, 0⟩ * (⟨1, 1⟩ : GaussianInt) ^ r := by
  rw [pow_add, pow4m]

theorem part1 (n : ℕ) (hn : 0 < n) : a (4 * n) = ((-4 : ℤ) ^ n - 1).natAbs := by
  have hre : (((⟨1, 1⟩ : GaussianInt) ^ (4 * n) - 1).re) = (-4 : ℤ) ^ n - 1 := by
    rw [pow4m, Zsqrtd.re_sub, Zsqrtd.re_one]
  have him : (((⟨1, 1⟩ : GaussianInt) ^ (4 * n) - 1).im) = 0 := by
    rw [pow4m, Zsqrtd.im_sub, Zsqrtd.im_one, sub_zero]
  have hne : (-4 : ℤ) ^ n - 1 ≠ 0 := by
    intro h
    have h1 : (-4 : ℤ) ^ n = 1 := by linarith
    have h2 : ((-4 : ℤ) ^ n).natAbs = 1 := by rw [h1]; rfl
    rw [Int.natAbs_pow] at h2
    have h3 : (4 : ℕ) ^ n = 1 := h2
    have h4 : 1 < (4 : ℕ) ^ n := Nat.one_lt_pow (by omega) (by norm_num)
    omega
  rw [a_of, hre, him, Int.gcd_zero_right]
  rw [hre, him, Int.gcd_zero_right]
  exact Int.natAbs_pos.mpr hne

theorem part2 (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) : a n = 1 := by
  obtain ⟨m, r, hr, hr0, rfl⟩ : ∃ m r, r < 4 ∧ r ≠ 0 ∧ n = 4 * m + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), fun h => h4 (Nat.dvd_of_mod_eq_zero h),
      (Nat.div_add_mod n 4).symm⟩
  have hg : Int.gcd (((⟨1, 1⟩ : GaussianInt) ^ (4 * m + r) - 1).re)
      (((⟨1, 1⟩ : GaussianInt) ^ (4 * m + r) - 1).im) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one, split]
    interval_cases r
    · exact absurd rfl hr0
    · simp only [pow_one, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one,
        Zsqrtd.re_mul, Zsqrtd.im_mul]
      exact ⟨-1, 1, by ring⟩
    · have e : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 2⟩ := by
        first | decide | rfl | (ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul])
      rw [e]
      simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one,
        Zsqrtd.re_mul, Zsqrtd.im_mul]
      exact ⟨-1, 0, by ring⟩
    · have e : (⟨1, 1⟩ : GaussianInt) ^ 3 = ⟨-2, 2⟩ := by
        first | decide | rfl | (ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul])
      rw [e]
      simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one,
        Zsqrtd.re_mul, Zsqrtd.im_mul]
      exact ⟨-1, -1, by ring⟩
  rw [a_of _ (by rw [hg]; norm_num), hg]

end A230368Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a230368.main :=
  ⟨A230368Aux.part1, A230368Aux.part2⟩

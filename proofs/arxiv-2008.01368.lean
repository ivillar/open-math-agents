import OMAStatements.S_arxiv_2008_01368
import Mathlib

-- Problem: arXiv 2008.01368, Theorems 3 and 8 for the prime-power map.
-- Upstream: formal-conjectures statements/arxiv-2008.01368.lean:0 (declaration OMA.S_arxiv_2008_01368.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Theorem 3: for `x ≥ 2`, `2 P(x) ≤ x` (a prime power is divided by its least prime factor;
otherwise Bertrand gives a prime in `(x/2, x]`, so `q(x) > x/2`). Hence if `P^[j](x) ≠ 1` then
`2^(j+1) ≤ x`, so the first time `m` with `P^[m](x) = 1` has `2^m ≤ x`, i.e. `T(x) ≤ log₂ x + 1`,
with equality only for `x = 2^m`; conversely `P^[j](2^k) = 2^(k-j)`.
Theorem 8: no number in `(2n)! + 2, ..., (2n)! + n` is a prime power. Given `y ≥ 1`, let `Q` be
the largest element of `{1} ∪ {prime powers}` up to `(2n)! + 1` with `n = y + 1`, and `x = Q + y`:
then `x` is not a prime power, `q(x) = Q`, `P(x) = y` and `S(x) = S(y) + 1`. -/

namespace PPMapAux

open OMA.S_arxiv_2008_01368
open Classical

theorem good_one : Good 1 := Or.inl rfl

theorem P_one : P 1 = 1 := by simp [P]

theorem two_le_pow (i : ℕ) (hi : 1 ≤ i) : 2 ≤ 2 ^ i :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi

theorem lt_pow2 : ∀ n : ℕ, n < 2 ^ n := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem P_half (x : ℕ) (hx : 2 ≤ x) : 2 * P x ≤ x ∧ 1 ≤ P x := by
  have hx1 : x ≠ 1 := by omega
  by_cases hpp : IsPrimePow x
  · have hP : P x = x / x.minFac := by simp [P, hx1, hpp]
    have hm := Nat.minFac_prime hx1
    have h2 := hm.two_le
    have hle : x.minFac ≤ x := Nat.minFac_le (by omega)
    rw [hP]
    constructor
    · have e : x / x.minFac * x.minFac = x := Nat.div_mul_cancel (Nat.minFac_dvd x)
      calc 2 * (x / x.minFac) ≤ x.minFac * (x / x.minFac) := Nat.mul_le_mul_right _ h2
        _ = x := by rw [mul_comm]; exact e
    · exact Nat.div_pos hle (by omega)
  · have hP : P x = x - q x := by simp [P, hx1, hpp]
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
    have hpg : Good p := Or.inr hp.isPrimePow
    have hq1 : p ≤ q x := Nat.le_findGreatest (by omega) hpg
    have hq2 : q x ≠ x := by
      intro h
      have hg : Good (q x) := Nat.findGreatest_spec (by omega : 1 ≤ x) good_one
      rw [h] at hg
      rcases hg with h1 | h1
      · exact hx1 h1
      · exact hpp h1
    have hq3 : q x ≤ x := Nat.findGreatest_le x
    rw [hP]
    constructor <;> omega

theorem L (j : ℕ) : ∀ x, 1 ≤ x → P^[j] x ≠ 1 → 2 ^ (j + 1) ≤ x := by
  induction j with
  | zero =>
    intro x hx h
    simp only [Function.iterate_zero, id] at h
    norm_num
    omega
  | succ j ih =>
    intro x hx h
    rcases Nat.lt_or_ge x 2 with h1 | h1
    · exfalso
      apply h
      have : x = 1 := by omega
      subst this
      exact Function.iterate_fixed P_one _
    · rw [Function.iterate_succ_apply] at h
      obtain ⟨h2, h3⟩ := P_half x h1
      have := ih (P x) h3 h
      rw [pow_succ]
      omega

theorem reach (x : ℕ) (hx : 1 ≤ x) : P^[x] x = 1 := by
  by_contra h
  have h1 := L x x hx h
  have h2 := lt_pow2 (x + 1)
  have h3 : 2 ^ (x + 1) = 2 * 2 ^ x := by ring
  have h4 := lt_pow2 x
  omega

theorem two_pow_le (x : ℕ) (hx : 1 ≤ x) : 2 ^ (sInf {m | P^[m] x = 1}) ≤ x := by
  rcases Nat.eq_zero_or_pos (sInf {m | P^[m] x = 1}) with h0 | h0
  · rw [h0]
    simpa using hx
  · have hnot : sInf {m | P^[m] x = 1} - 1 ∉ {m | P^[m] x = 1} :=
      Nat.notMem_of_lt_sInf (by omega)
    have := L (sInf {m | P^[m] x = 1} - 1) x hx hnot
    rwa [show sInf {m | P^[m] x = 1} - 1 + 1 = sInf {m | P^[m] x = 1} by omega] at this

theorem P_two_pow (i : ℕ) : P (2 ^ (i + 1)) = 2 ^ i := by
  have h1 : 2 ^ (i + 1) ≠ 1 := by
    have := two_le_pow (i + 1) (by omega)
    omega
  have h2 : IsPrimePow (2 ^ (i + 1)) :=
    (isPrimePow_nat_iff _).mpr ⟨2, i + 1, Nat.prime_two, by omega, rfl⟩
  have h3 : (2 ^ (i + 1)).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (dvd_pow_self 2 (by omega))
  simp only [P, if_neg h1, if_pos h2, h3]
  rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]

theorem iter_two_pow (k : ℕ) : ∀ j ≤ k, P^[j] (2 ^ k) = 2 ^ (k - j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega),
      show k - j = (k - (j + 1)) + 1 by omega, P_two_pow]

theorem T_two_pow (k : ℕ) : T (2 ^ k) = k + 1 := by
  have hk : P^[k] (2 ^ k) = 1 := by rw [iter_two_pow k k le_rfl, Nat.sub_self, pow_zero]
  unfold T
  congr 1
  apply le_antisymm
  · exact Nat.sInf_le hk
  · apply le_csInf ⟨k, hk⟩
    intro j hj
    by_contra hlt
    push_neg at hlt
    have hj' : P^[j] (2 ^ k) = 1 := hj
    rw [iter_two_pow k j (by omega)] at hj'
    have := two_le_pow (k - j) (by omega)
    omega

theorem part1 (x : ℕ) (hx : 1 ≤ x) : (T x : ℝ) ≤ Real.logb 2 x + 1 ∧
      ((T x : ℝ) = Real.logb 2 x + 1 ↔ ∃ m : ℕ, x = 2 ^ m) := by
  have hT : T x = sInf {m | P^[m] x = 1} + 1 := rfl
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have h2 := two_pow_le x hx
  generalize sInf {m | P^[m] x = 1} = m at hT h2
  have hlog : (m : ℝ) ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hx0, Real.rpow_natCast]
    exact_mod_cast h2
  refine ⟨by rw [hT]; push_cast; linarith, ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · rw [hT] at h
    push_cast at h
    refine ⟨m, ?_⟩
    have e : Real.logb 2 x = m := by linarith
    have := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hx0
    rw [e, Real.rpow_natCast] at this
    exact_mod_cast this.symm
  · subst hk
    rw [T_two_pow k]
    push_cast
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

theorem not_pp_fact (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ¬ IsPrimePow ((2 * n).factorial + k) := by
  intro h
  obtain ⟨p, e, hp, he, hpe⟩ := (isPrimePow_nat_iff _).mp h
  have hkM : k ∣ (2 * n).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hkpe : k ∣ p ^ e := by
    rw [hpe]
    exact (Nat.dvd_add_right hkM).mpr (dvd_refl k)
  obtain ⟨a, hae, hka⟩ := (Nat.dvd_prime_pow hp).mp hkpe
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, pow_zero] at hka
      omega
    · exact h0
  have hprod : k * (2 * k) ∣ (2 * n).factorial := by
    have h1 : k * (2 * k) ∣ (2 * k).factorial := by
      rw [← Nat.mul_factorial_pred (by omega : 2 * k ≠ 0), mul_comm k]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by omega) (by omega))
    exact h1.trans (Nat.factorial_dvd_factorial (by omega))
  have hpa1 : p ^ (a + 1) ∣ (2 * n).factorial := by
    have : p ^ (a + 1) ∣ k * (2 * k) := by
      rw [hka, pow_succ]
      exact Nat.mul_dvd_mul (dvd_refl _) (Dvd.dvd.mul_left (dvd_pow_self p (by omega)) 2)
    exact this.trans hprod
  have hpos : 0 < (2 * n).factorial := Nat.factorial_pos _
  have hea : a + 1 ≤ e := by
    by_contra hlt
    push_neg at hlt
    have : p ^ e ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hdvd : p ^ (a + 1) ∣ (2 * n).factorial + k := by
    rw [← hpe]
    exact pow_dvd_pow p hea
  have hk' : p ^ (a + 1) ∣ k := (Nat.dvd_add_right hpa1).mp hdvd
  rw [hka] at hk'
  have h5 := Nat.le_of_dvd (pow_pos hp.pos a) hk'
  have h6 : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

theorem extend (y : ℕ) (hy : 1 ≤ y) : ∃ x, 2 ≤ x ∧ ¬ Good x ∧ P x = y := by
  obtain ⟨M, hM⟩ : ∃ M, M = (2 * (y + 1)).factorial := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Nat.findGreatest Good (M + 1) := ⟨_, rfl⟩
  have hQg : Good Q := by rw [hQ]; exact Nat.findGreatest_spec (by omega : 1 ≤ M + 1) good_one
  have hQle : Q ≤ M + 1 := by rw [hQ]; exact Nat.findGreatest_le _
  have hQ1 : 1 ≤ Q := by
    by_contra h
    push_neg at h
    have h0 : Q = 0 := by omega
    rw [h0] at hQg
    rcases hQg with h1 | h1
    · omega
    · exact not_isPrimePow_zero h1
  have hnone : ∀ z, Q < z → z ≤ Q + y → ¬ Good z := by
    intro z hz1 hz2 hg
    rcases Nat.lt_or_ge (M + 1) z with h | h
    · have hz : z = (2 * (y + 1)).factorial + (z - M) := by omega
      rcases hg with h1 | h1
      · omega
      · rw [hz] at h1
        exact not_pp_fact (y + 1) (z - M) (by omega) (by omega) h1
    · rw [hQ] at hz1
      exact Nat.findGreatest_is_greatest hz1 h hg
  have hng := hnone (Q + y) (by omega) le_rfl
  refine ⟨Q + y, by omega, hng, ?_⟩
  have hq : q (Q + y) = Q := by
    unfold q
    rw [Nat.findGreatest_eq_iff]
    exact ⟨by omega, fun _ => hQg, fun k hk1 hk2 => hnone k hk1 hk2⟩
  have h1 : Q + y ≠ 1 := by omega
  have h2 : ¬ IsPrimePow (Q + y) := fun h => hng (Or.inr h)
  simp only [P, if_neg h1, if_neg h2, hq]
  omega

theorem S_succ (x y : ℕ) (hy : 1 ≤ y) (hgx : ¬ Good x) (hPx : P x = y) : S x = S y + 1 := by
  have hreach : P^[y] y = 1 := reach y hy
  have hne : ({m | Good (P^[m] y)} : Set ℕ).Nonempty :=
    ⟨y, by show Good (P^[y] y); rw [hreach]; exact good_one⟩
  have hmem : Good (P^[sInf {m | Good (P^[m] y)}] y) := Nat.sInf_mem hne
  have hA : Good (P^[sInf {m | Good (P^[m] y)} + 1] x) := by
    rw [Function.iterate_succ_apply, hPx]
    exact hmem
  unfold S
  congr 1
  apply le_antisymm
  · exact Nat.sInf_le hA
  · apply le_csInf (show ({m | Good (P^[m] x)} : Set ℕ).Nonempty from ⟨_, hA⟩)
    intro m hm
    rcases m with _ | m
    · exact absurd hm hgx
    · have hm' : Good (P^[m] y) := by
        have h0 : Good (P^[m + 1] x) := hm
        rwa [Function.iterate_succ_apply, hPx] at h0
      have := Nat.sInf_le (show m ∈ {m | Good (P^[m] y)} from hm')
      omega

theorem part2 : ∀ B : ℕ, ∃ x : ℕ, B ≤ S x := by
  have h : ∀ B : ℕ, ∃ x, 1 ≤ x ∧ B ≤ S x := by
    intro B
    induction B with
    | zero => exact ⟨1, le_rfl, Nat.zero_le _⟩
    | succ B ih =>
      obtain ⟨y, hy, hB⟩ := ih
      obtain ⟨x, hx2, hgx, hPx⟩ := extend y hy
      exact ⟨x, by omega, by rw [S_succ x y hy hgx hPx]; omega⟩
  intro B
  obtain ⟨x, _, hx⟩ := h B
  exact ⟨x, hx⟩

theorem solve :
    (∀ x : ℕ, 1 ≤ x → (T x : ℝ) ≤ Real.logb 2 x + 1 ∧
      ((T x : ℝ) = Real.logb 2 x + 1 ↔ ∃ m : ℕ, x = 2 ^ m)) ∧
    ∀ B : ℕ, ∃ x : ℕ, B ≤ S x :=
  ⟨fun x hx => part1 x hx, part2⟩

end PPMapAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01368.main := PPMapAux.solve

import OMAStatements.S_oeis_a036987
import Mathlib

-- Problem: A036987: Fredholm-Rueppel sequence.
-- Upstream: formal-conjectures statements/oeis-a036987.lean:0 (declaration OMA.S_oeis_a036987.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! First, A191898(n,k) = c(n,k) := Σ_{d | gcd(n,k)} d μ(d): c(·,k) has period k and its sum over a
period is k Σ_{d|k} μ(d) = 0 for k ≥ 2, which is the recursion. Then
Σ_{k=1..n} c(n,k) (-1)^((n-1)(k-1)) = Σ_{d|n} d μ(d) Σ_{t<n/d} (-1)^((n-1)(d(t+1)-1)).
For odd n every sign is 1 and the total is n Σ_{d|n} μ(d) = n [n = 1]. For even n the inner sum is
-(n/d) for even d and 0 for odd d, so the total is -n Σ_{d|n, d even} μ(d) = n Σ_{d | m} μ(d)
= n [m = 1], where m is the odd part of n. In both cases it is n when n is a power of 2, else 0. -/

namespace OMA.P_oeis_a036987

open OMA.S_oeis_a036987 Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private lemma T_one_right (n : ℕ) (hn : 1 ≤ n) : T n 1 = 1 := by
  rw [T, dif_neg (by omega), if_pos (Or.inl rfl)]

private lemma T_one_left (k : ℕ) (hk : 1 ≤ k) : T 1 k = 1 := by
  rw [T, dif_neg (by omega), if_pos (Or.inr rfl)]

private lemma T_le (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    T n k = -∑ j ∈ range (k - 1), T (n - (j + 1)) k := by
  rw [T, dif_neg (by omega), if_neg (by omega), if_pos hkn]

private lemma T_lt (n k : ℕ) (hn : 2 ≤ n) (hnk : n < k) :
    T n k = -∑ j ∈ range (n - 1), T (k - (j + 1)) n := by
  rw [T, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]

private def c (n k : ℕ) : ℤ := ∑ d ∈ (Nat.gcd n k).divisors, (d : ℤ) * μ d

private lemma sum_mu (n : ℕ) : ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  exact h

private lemma c_one_right (n : ℕ) : c n 1 = 1 := by simp [c]

private lemma c_one_left (k : ℕ) : c 1 k = 1 := by simp [c]

private lemma c_comm (n k : ℕ) : c n k = c k n := by rw [c, c, Nat.gcd_comm]

private lemma c_period (x k : ℕ) : c (x + k) k = c x k := by
  simp only [c, Nat.gcd_add_self_left]

private lemma c_filter (x k : ℕ) (hk : k ≠ 0) :
    c x k = ∑ d ∈ k.divisors, if d ∣ x then (d : ℤ) * μ d else 0 := by
  rw [c, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨⟨h2, hk⟩, h1⟩
  · rintro ⟨⟨h2, -⟩, h1⟩
    exact ⟨⟨h1, h2⟩, fun h => hk h.2⟩

private lemma period_sum (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ range k, c (r + 1) k = (k : ℤ) * (if k = 1 then 1 else 0) := by
  rw [Finset.sum_congr rfl (fun r _ => c_filter (r + 1) k (by omega)), Finset.sum_comm]
  have h : ∀ d ∈ k.divisors,
      ∑ r ∈ range k, (if d ∣ r + 1 then (d : ℤ) * μ d else 0) = (k : ℤ) * μ d := by
    intro d hd
    rw [← Finset.sum_filter, Finset.sum_const, Nat.card_multiples, nsmul_eq_mul]
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdk]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, sum_mu]

private lemma Z (k m : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) : ∑ j ∈ range k, c (m - j) k = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : ∀ j ∈ range k, c (k - j) k = (fun r => c (r + 1) k) (k - 1 - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      show c (k - j) k = c (k - 1 - j + 1) k
      congr 1
      omega
    rw [Finset.sum_congr rfl h, Finset.sum_range_reflect (fun r => c (r + 1) k) k,
      period_sum k (by omega), if_neg (by omega), mul_zero]
  | succ m hkm ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [Finset.sum_range_succ] at ih
    have hp : c (m + 1) (k' + 1) = c (m - k') (k' + 1) := by
      rw [show m + 1 = (m - k') + (k' + 1) by omega, c_period]
    rw [hp]
    linarith

private lemma TC : ∀ s n k : ℕ, n + k = s → 1 ≤ n → 1 ≤ k → T n k = c n k := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n k hs hn hk
    by_cases hk1 : k = 1
    · subst hk1
      rw [T_one_right n hn, c_one_right]
    by_cases hn1 : n = 1
    · subst hn1
      rw [T_one_left k hk, c_one_left]
    by_cases hkn : k ≤ n
    · rw [T_le n k (by omega) hkn]
      have hZ := Z k n (by omega) hkn
      have e : ∑ j ∈ range (k - 1), T (n - (j + 1)) k = ∑ j ∈ range (k - 1), c (n - (j + 1)) k :=
        Finset.sum_congr rfl (fun j hj => by
          rw [Finset.mem_range] at hj
          exact ih _ (by omega) _ _ rfl (by omega) hk)
      rw [e]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Finset.sum_range_succ', Nat.sub_zero] at hZ
      simp only [Nat.add_sub_cancel]
      linarith
    · push_neg at hkn
      rw [T_lt n k (by omega) hkn]
      have hZ := Z n k (by omega) hkn.le
      have e : ∑ j ∈ range (n - 1), T (k - (j + 1)) n = ∑ j ∈ range (n - 1), c (k - (j + 1)) n :=
        Finset.sum_congr rfl (fun j hj => by
          rw [Finset.mem_range] at hj
          exact ih _ (by omega) _ _ rfl (by omega) hn)
      rw [e, c_comm n k]
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ', Nat.sub_zero] at hZ
      simp only [Nat.add_sub_cancel]
      linarith

/-- The multiples of d in (0, n], reindexed. -/
private lemma R (d q : ℕ) (hd : 0 < d) (f : ℕ → ℤ) :
    ∑ k ∈ Ioc 0 (d * q), (if d ∣ k then f k else 0) = ∑ t ∈ range q, f (d * (t + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (d * q)) (by nlinarith : d * q ≤ d * (q + 1)),
      ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single (d * (q + 1))]
    · rw [if_pos (Dvd.intro _ rfl)]
    · intro b hb hne
      rw [Finset.mem_Ioc] at hb
      rw [if_neg]
      rintro ⟨t, rfl⟩
      have h1 : q < t := Nat.lt_of_mul_lt_mul_left hb.1
      have h2 : t ≤ q + 1 := Nat.le_of_mul_le_mul_left hb.2 hd
      have h3 : t ≠ q + 1 := fun h => hne (by rw [h])
      omega
    · intro h
      exfalso
      apply h
      rw [Finset.mem_Ioc]
      constructor <;> nlinarith

private lemma SW (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℤ) :
    ∑ k ∈ Icc 1 n, c n k * f k =
      ∑ d ∈ n.divisors, (d : ℤ) * μ d * ∑ t ∈ range (n / d), f (d * (t + 1)) := by
  have hI : Icc 1 n = Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI]
  simp_rw [c_comm n, c_filter _ n (by omega), Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  obtain ⟨q, hq⟩ := hdn
  rw [Finset.mul_sum, hq, Nat.mul_div_cancel_left q hd0]
  have h := R d q hd0 (fun k => (d : ℤ) * μ d * f k)
  beta_reduce at h
  rw [← h]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> ring

private lemma alt (M : ℕ) : ∑ t ∈ range (2 * M), (-1 : ℤ) ^ t = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      pow_succ, pow_mul]
    norm_num

private lemma odd_divisors (e m : ℕ) (hm : Odd m) :
    (2 ^ e * m).divisors.filter Odd = m.divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_two_left.mpr h2).symm.pow_right e) h1,
      hm.pos.ne'⟩
  · rintro ⟨h1, -⟩
    refine ⟨⟨Dvd.dvd.mul_left h1 _, (Nat.mul_pos (by positivity) hm.pos).ne'⟩, ?_⟩
    exact Odd.of_dvd_nat hm h1

private lemma pow2_iff (e m : ℕ) (hm : Odd m) : (∃ j, 2 ^ e * m = 2 ^ j) ↔ m = 1 := by
  constructor
  · rintro ⟨j, hj⟩
    by_contra hne
    have h3 : 3 ≤ m := by obtain ⟨r, hr⟩ := hm; omega
    rcases le_total j e with hje | hje
    · have : 2 ^ j ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hje
      have : 2 ^ e * 3 ≤ 2 ^ e * m := Nat.mul_le_mul_left _ h3
      have : 0 < 2 ^ e := by positivity
      omega
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hje
      rw [pow_add] at hj
      have h' := Nat.eq_of_mul_eq_mul_left (by positivity) hj
      cases c with
      | zero => simp at h'; exact hne h'
      | succ c =>
        rw [pow_succ] at h'
        have : Even m := ⟨2 ^ c, by rw [h']; ring⟩
        exact (Nat.not_even_iff_odd.mpr hm) this
  · rintro rfl
    exact ⟨e, by ring⟩

open Classical in
private lemma S_eval (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, c n k * (-1) ^ ((n - 1) * (k - 1)) = (n : ℤ) * (if ∃ j, n = 2 ^ j then 1 else 0) := by
  rw [SW n hn]
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rcases Nat.even_or_odd n with hev | hod
  · -- n even, so e ≥ 1
    have hodd1 : Odd (n - 1) := by obtain ⟨r, hr⟩ := hev; exact ⟨r - 1, by omega⟩
    have inner : ∀ d ∈ n.divisors, (d : ℤ) * μ d *
        ∑ t ∈ range (n / d), (-1 : ℤ) ^ ((n - 1) * (d * (t + 1) - 1)) =
          if Even d then -(n : ℤ) * μ d else 0 := by
      intro d hd
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have hsign : ∀ x : ℕ, (-1 : ℤ) ^ ((n - 1) * x) = (-1) ^ x := by
        intro x
        rw [pow_mul, hodd1.neg_one_pow]
      simp_rw [hsign]
      split_ifs with hde
      · have hterm : ∀ t ∈ range (n / d), (-1 : ℤ) ^ (d * (t + 1) - 1) = -1 := by
          intro t _
          apply Odd.neg_one_pow
          obtain ⟨r, hr⟩ := hde
          exact ⟨r * (t + 1) - 1, by
            have : 1 ≤ r * (t + 1) := by
              have : 1 ≤ r := by omega
              nlinarith
            rw [hr]
            have : (r + r) * (t + 1) = 2 * (r * (t + 1)) := by ring
            omega⟩
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : ((n / d : ℕ) : ℤ) * (d : ℤ) = n := by rw [← Nat.cast_mul, Nat.div_mul_cancel hdn]
        linear_combination (-(μ d : ℤ)) * this
      · have hdo : Odd d := Nat.not_even_iff_odd.mp hde
        have hterm : ∀ t ∈ range (n / d), (-1 : ℤ) ^ (d * (t + 1) - 1) = (-1) ^ t := by
          intro t _
          obtain ⟨r, hr⟩ := hdo
          rw [show d * (t + 1) - 1 = 2 * (r * (t + 1)) + t by rw [hr]; ring_nf; omega, pow_add,
            pow_mul]
          norm_num
        have hev2 : Even (n / d) := by
          obtain ⟨q, hq⟩ := hdn
          rw [hq, Nat.mul_div_cancel_left q hd0]
          rw [hq] at hev
          exact (Nat.even_mul.mp hev).resolve_left (Nat.not_even_iff_odd.mpr hdo)
        obtain ⟨M, hM⟩ := hev2
        rw [Finset.sum_congr rfl hterm, hM, show M + M = 2 * M by ring, alt, mul_zero]
    rw [Finset.sum_congr rfl inner, ← Finset.sum_filter, ← Finset.mul_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not n.divisors Even (fun d => (μ d : ℤ))
    rw [sum_mu, if_neg (by obtain ⟨r, hr⟩ := hev; omega)] at hsplit
    have hodds : ∑ d ∈ n.divisors.filter (fun d => ¬Even d), (μ d : ℤ) = if m = 1 then 1 else 0 := by
      have : n.divisors.filter (fun d => ¬Even d) = m.divisors := by
        rw [← odd_divisors e m hm, hnm]
        congr 1
        ext d
        exact Nat.not_even_iff_odd
      rw [this, sum_mu]
    rw [hodds] at hsplit
    have hp : (∃ j, n = 2 ^ j) ↔ m = 1 := by rw [hnm]; exact pow2_iff e m hm
    by_cases h1 : m = 1
    · rw [if_pos h1] at hsplit
      rw [if_pos (hp.mpr h1)]
      linear_combination (-(n : ℤ)) * hsplit
    · rw [if_neg h1] at hsplit
      rw [if_neg (fun h => h1 (hp.mp h))]
      linear_combination (-(n : ℤ)) * hsplit
  · -- n odd: every sign is +1
    have hev1 : Even (n - 1) := by obtain ⟨r, hr⟩ := hod; exact ⟨r, by omega⟩
    have inner : ∀ d ∈ n.divisors, (d : ℤ) * μ d *
        ∑ t ∈ range (n / d), (-1 : ℤ) ^ ((n - 1) * (d * (t + 1) - 1)) = (n : ℤ) * μ d := by
      intro d hd
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hsign : ∀ t ∈ range (n / d), (-1 : ℤ) ^ ((n - 1) * (d * (t + 1) - 1)) = 1 := by
        intro t _
        rw [pow_mul, hev1.neg_one_pow, one_pow]
      rw [Finset.sum_congr rfl hsign, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have : (d : ℤ) * ((n / d : ℕ) : ℤ) = n := by rw [← Nat.cast_mul, Nat.mul_div_cancel' hdn]
      linear_combination (μ d : ℤ) * this
    rw [Finset.sum_congr rfl inner, ← Finset.mul_sum, sum_mu]
    have hp : (∃ j, n = 2 ^ j) ↔ n = 1 := by
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | zero => simpa using hj
        | succ j =>
          exfalso
          rw [pow_succ] at hj
          have : Even n := ⟨2 ^ j, by rw [hj]; ring⟩
          exact (Nat.not_even_iff_odd.mpr hod) this
      · rintro rfl
        exact ⟨0, rfl⟩
    by_cases h1 : n = 1
    · rw [if_pos h1, if_pos (hp.mpr h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hp.mp h))]

end OMA.P_oeis_a036987

open OMA.P_oeis_a036987 in
theorem OMA.solution : type_of% @OMA.S_oeis_a036987.main := by
  classical
  intro n hn
  have hcos : ∀ k ∈ Finset.Icc 1 n,
      ((OMA.S_oeis_a036987.T n k : ℤ) : ℝ) * Real.cos (Real.pi * ((n : ℝ) - 1) * ((k : ℝ) - 1)) =
        (((c n k * (-1) ^ ((n - 1) * (k - 1)) : ℤ)) : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have harg : Real.pi * ((n : ℝ) - 1) * ((k : ℝ) - 1) = (((n - 1) * (k - 1) : ℕ) : ℝ) * Real.pi := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k)]
      ring
    rw [harg, Real.cos_nat_mul_pi, TC (n + k) n k rfl hn (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hcos, ← Int.cast_sum, S_eval n hn]
  have hnn : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold OMA.S_oeis_a036987.a
  simp only [hnn]
  by_cases hp : ∃ j, n = 2 ^ j
  · have hp' : ∃ m : ℕ, n = 2 ^ m := hp
    rw [if_pos hp', if_pos hp]
    push_cast
    field_simp
  · have hp' : ¬∃ m : ℕ, n = 2 ^ m := hp
    rw [if_neg hp', if_neg hp]
    push_cast
    simp

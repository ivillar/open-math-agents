import OMAStatements.S_oeis_a260147

-- Problem: oeis-a260147, a(2^n) = 1 for n > 0 and a(p) = p + 1 for primes p > 3.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- For a prime p > 3 the divisors are 1 and p: k = 1 gives C(2, p-1) + C(p, 1) = 0 + p (p is odd)
-- and k = p gives C(2p, 0) + C(1, 2p-1) = 1. For m = 2^n the divisors are 2^j, j = 0..n. The term
-- j = n is C(2^(n+1), 0) + C(1, 2^(n+1)-1) = 1. For j < n the quotient 2^(n-j) is even, so the
-- term is C(2^(j+1), 2^(n-j)-1) - C(2^(n-j), 2^(j+1)-1), which changes sign under j ↦ n-1-j;
-- these terms cancel in pairs.

namespace A260147Aux

open OMA.S_oeis_a260147

theorem prime_case (p : ℕ) (hp : p.Prime) (h3 : 3 < p) : a p = (p : ℤ) + 1 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  unfold a
  rw [if_neg hp0, Nat.Prime.divisors hp, Finset.sum_pair (Ne.symm hp.one_lt.ne')]
  rw [Nat.div_one, Nat.div_self hp.pos]
  obtain ⟨k, hk⟩ := hp.eq_two_or_odd'.resolve_left (by omega)
  have hc1 : Nat.choose (2 * 1) (p - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hc2 : Nat.choose 1 (2 * p - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hs : ((-1 : ℤ)) ^ (p + 1) = 1 := by
    rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
    norm_num
  rw [hc1, hc2, hs]
  simp

theorem term_neg (n j : ℕ) (hj : j < n) :
    ((Nat.choose (2 * 2 ^ j) (2 ^ n / 2 ^ j - 1) : ℤ) +
        (-1) ^ (2 ^ n / 2 ^ j + 1) * (Nat.choose (2 ^ n / 2 ^ j) (2 * 2 ^ j - 1) : ℤ)) =
      (Nat.choose (2 ^ (j + 1)) (2 ^ (n - j) - 1) : ℤ) -
        (Nat.choose (2 ^ (n - j)) (2 ^ (j + 1) - 1) : ℤ) := by
  have hd : 2 ^ n / 2 ^ j = 2 ^ (n - j) := Nat.pow_div hj.le (by norm_num)
  have h2 : 2 * 2 ^ j = 2 ^ (j + 1) := by ring
  rw [hd, h2]
  have hs : ((-1 : ℤ)) ^ (2 ^ (n - j) + 1) = -1 := by
    obtain ⟨t, ht⟩ : ∃ t, n - j = t + 1 := ⟨n - j - 1, by omega⟩
    have he : Even (2 ^ (n - j)) := by
      rw [ht]
      exact ⟨2 ^ t, by ring⟩
    rw [pow_succ, he.neg_one_pow]
    norm_num
  rw [hs]
  ring

theorem pow_case (n : ℕ) (hn : 0 < n) : a (2 ^ n) = 1 := by
  unfold a
  rw [if_neg (by positivity), Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Nat.div_self (by positivity)]
  have hlast : ((Nat.choose (2 * 2 ^ n) (1 - 1) : ℤ) +
      (-1) ^ (1 + 1) * (Nat.choose 1 (2 * 2 ^ n - 1) : ℤ)) = 1 := by
    have : Nat.choose 1 (2 * 2 ^ n - 1) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    rw [this]
    simp
  rw [hlast]
  have hsum : ∑ j ∈ Finset.range n, ((Nat.choose (2 * 2 ^ j) (2 ^ n / 2 ^ j - 1) : ℤ) +
      (-1) ^ (2 ^ n / 2 ^ j + 1) * (Nat.choose (2 ^ n / 2 ^ j) (2 * 2 ^ j - 1) : ℤ)) =
      ∑ j ∈ Finset.range n, ((Nat.choose (2 ^ (j + 1)) (2 ^ (n - j) - 1) : ℤ) -
        (Nat.choose (2 ^ (n - j)) (2 ^ (j + 1) - 1) : ℤ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact term_neg n j (Finset.mem_range.mp hj)
  rw [hsum]
  set g : ℕ → ℤ := fun j => (Nat.choose (2 ^ (j + 1)) (2 ^ (n - j) - 1) : ℤ) -
      (Nat.choose (2 ^ (n - j)) (2 ^ (j + 1) - 1) : ℤ) with hg
  have hr := Finset.sum_range_reflect g n
  have hneg : ∀ j ∈ Finset.range n, g (n - 1 - j) = - g j := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [hg]
    rw [show n - 1 - j + 1 = n - j by omega, show n - (n - 1 - j) = j + 1 by omega]
    ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hr
  have h0 : ∑ j ∈ Finset.range n, g j = 0 := by linarith
  rw [h0]
  simp

end A260147Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a260147.main :=
  ⟨A260147Aux.pow_case, fun p hp h3 => A260147Aux.prime_case p hp h3⟩

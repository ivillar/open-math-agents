import OMAStatements.S_oeis_a281882
import Mathlib

-- Problem: A281882: the only primes p with tau(sigma(p)) prime are 2 and 3.
-- Upstream: formal-conjectures statements/oeis-a281882.lean:0 (declaration OMA.S_oeis_a281882.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Greathouse's argument. For an odd prime `p`, `sigma(p) = p + 1 = 2^k m` with `m` odd and
`k ≥ 1`, so `tau(p + 1) = (k + 1) tau(m)` is prime only if `m = 1` and `k + 1` is prime. Then
`p = 2^k - 1` is prime, so `k` is prime, and `k`, `k + 1` both prime forces `k = 2`, `p = 3`. -/

namespace OMA.A281882Aux

open OMA.S_oeis_a281882

theorem sigma_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  ring

theorem solve : ∀ p : ℕ, p.Prime → (IsTerm p ↔ p = 2 ∨ p = 3) := by
  intro p hp
  unfold IsTerm
  rw [sigma_prime hp]
  constructor
  · intro hτ
    by_contra hne
    push_neg at hne
    have hodd : Odd p := hp.odd_of_ne_two hne.1
    obtain ⟨k, m, hm, hpm⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
    have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm).pow_left k
    have hcard : (p + 1).divisors.card = (k + 1) * m.divisors.card := by
      rw [hpm, Nat.Coprime.card_divisors_mul hcop, ← ArithmeticFunction.sigma_zero_apply,
        ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hpm
      obtain ⟨r, hr⟩ := hodd
      obtain ⟨s, hs⟩ := hm
      omega
    rw [hcard, Nat.prime_mul_iff] at hτ
    rcases hτ with ⟨hk1, hm1⟩ | ⟨_, hk1⟩
    · rw [Nat.divisors_card_eq_one_iff] at hm1
      subst hm1
      rw [mul_one] at hpm
      have hk1' : k ≠ 1 := by
        rintro rfl
        have := hp.two_le
        omega
      have hp' : (2 ^ k - 1).Prime := by
        rw [show 2 ^ k - 1 = p by omega]
        exact hp
      have hkp := (Nat.prime_of_pow_sub_one_prime hk1' hp').2
      rcases hkp.eq_two_or_odd with h2 | h2
      · subst h2
        apply hne.2
        norm_num at hpm
        omega
      · rcases hk1.eq_two_or_odd with h3 | h3
        · omega
        · omega
    · omega
  · rintro (rfl | rfl) <;> decide

end OMA.A281882Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a281882.main := OMA.A281882Aux.solve

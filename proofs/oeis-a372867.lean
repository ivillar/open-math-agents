import OMAStatements.S_oeis_a372867
import Mathlib

/-!
OEIS A372867 (McEachen's conjecture). If `n` is odd then `3 ∣ 2^n + 1 = 2 · 4^k + 1`, and as
`2^n + 1` is odd its least prime factor is `3`. So when the least prime factor is not `3`, `n = 2m`
is even and `2^n + 1 = 4^m + 1` itself.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a372867.main := by
  intro n hnp h3
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m, ?_⟩
    rw [show (4 : ℕ) ^ m = 2 ^ (m + m) by rw [← two_mul, pow_mul]; norm_num]
  · exfalso
    apply h3
    have h4 : 4 ^ m % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have hp : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
    have hdvd : 3 ∣ 2 ^ (2 * m + 1) + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [hp]
      omega
    have hev : 2 ∣ 2 ^ (2 * m + 1) := dvd_pow_self 2 (by omega)
    have hne1 : 2 ^ (2 * m + 1) + 1 ≠ 1 := by
      have : 0 < 2 ^ (2 * m + 1) := by positivity
      omega
    have hpr := Nat.minFac_prime hne1
    have hle := Nat.minFac_le_of_dvd (by norm_num) hdvd
    have h2 : (2 ^ (2 * m + 1) + 1).minFac ≠ 2 := by
      intro h
      have := Nat.minFac_dvd (2 ^ (2 * m + 1) + 1)
      rw [h] at this
      omega
    have := hpr.two_le
    omega

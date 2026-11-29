import OMAStatements.S_oeis_a377321
import Mathlib

-- Problem: OEIS A377321
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Under strong Goldbach, 2n = p + q with primes p ≠ q, so n - k and n + k are both prime for
k = |n - p| > 0. Hence k0 = A082467(n) is attained: n - k0 and n + k0 are primes, so k0 < n, and
both have exactly one distinct prime factor. The witness is k = k0. -/

open OMA.S_oeis_a377321

theorem OMA.solution : type_of% @OMA.S_oeis_a377321.main := by
  intro hG n hn
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := hG (2 * n) (even_two_mul n) (by omega)
  have hne : ({k : ℕ | 0 < k ∧ (n - k).Prime ∧ (n + k).Prime} : Set ℕ).Nonempty := by
    rcases lt_or_gt_of_ne hpq with h | h
    · refine ⟨n - p, by omega, ?_, ?_⟩
      · have e : n - (n - p) = p := by omega
        rw [e]; exact hp
      · have e : n + (n - p) = q := by omega
        rw [e]; exact hq
    · refine ⟨n - q, by omega, ?_, ?_⟩
      · have e : n - (n - q) = q := by omega
        rw [e]; exact hq
      · have e : n + (n - q) = p := by omega
        rw [e]; exact hp
  obtain ⟨h0, h1, h2⟩ := Nat.sInf_mem hne
  refine ⟨A082467 n, h0, ?_, le_rfl, ?_⟩
  · unfold A082467
    have := h1.two_le
    omega
  · unfold A082467
    rw [Nat.Prime.primeFactors h1, Nat.Prime.primeFactors h2]
    simp

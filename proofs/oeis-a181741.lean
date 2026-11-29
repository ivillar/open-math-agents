import OMAStatements.S_oeis_a181741
import Mathlib

-- Problem: OEIS A181741, Mathar's two descriptions of the primes 2^t - 2^k - 1 (k ≥ 1).
-- Upstream: formal-conjectures statements/oeis-a181741.lean:0 (declaration OMA.S_oeis_a181741.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! DISPROOF. The second description fails at the prime 2: its binary expansion `10` has exactly
one 0, so 2 is a prime in A089633, but `2 = 2^t - 2^k - 1` with `k ≥ 1` is impossible
(for `t = 0` the right side is negative, for `t ≥ 1` it is odd). (The first description, with
A081118, does hold; only the conjunction stated in `main` is refuted.) -/

namespace A181741Aux

open OMA.S_oeis_a181741

theorem two_mem : (2 : ℕ) ∈ {p : ℕ | p.Prime} ∩ {m : ℕ | IsA089633 m} := by
  refine ⟨Nat.prime_two, ?_⟩
  show zeros 2 ≤ 1
  simp [zeros]

theorem two_not : ¬ IsA181741 2 := by
  rintro ⟨-, t, k, hk, he⟩
  push_cast at he
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases t with _ | t'
  · have : (0 : ℤ) < 2 ^ (k' + 1) := by positivity
    simp only [pow_zero] at he
    linarith
  · have e1 : (2 : ℤ) ^ (t' + 1) = 2 * 2 ^ t' := by ring
    have e2 : (2 : ℤ) ^ (k' + 1) = 2 * 2 ^ k' := by ring
    rw [e1, e2] at he
    omega

theorem refute : ¬ ({p : ℕ | IsA181741 p} = {p : ℕ | p.Prime} ∩ {m : ℕ | IsA081118 m} ∧
    {p : ℕ | IsA181741 p} = {p : ℕ | p.Prime} ∩ {m : ℕ | IsA089633 m}) := by
  rintro ⟨-, h⟩
  have h2 := two_mem
  rw [← h] at h2
  exact two_not h2

end A181741Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181741.main) := A181741Aux.refute

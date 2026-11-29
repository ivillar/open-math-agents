import OMAStatements.S_oeis_a175073
import Mathlib

/-!
OEIS A175073 (Harvey P. Dale's conjecture): every prime reaches 1 or 2. By Bertrand's postulate
the largest prime `p < r` satisfies `r < 2p` for `r ≥ 3`, so `r mod p = r - p` lies in `[1, r)`.
The trajectory therefore decreases strictly and stays positive while it is at least 3, so it
reaches 1 or 2.
-/

namespace V26A175073

open OMA.S_oeis_a175073

lemma key (r : ℕ) (hr : 3 ≤ r) :
    (prevPrime r).Prime ∧ prevPrime r < r ∧ r < 2 * prevPrime r := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (r / 2) (by omega)
  have hpr : p ≤ r - 1 := by
    rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hpr' : p ≤ r := by omega
      rcases Nat.lt_or_ge p r with h | h
      · omega
      · exfalso
        have hpeq : p = r := by omega
        have h2 : 2 ∣ p := ⟨m, by omega⟩
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
        omega
    · omega
  unfold prevPrime
  refine ⟨Nat.findGreatest_spec hpr hp, ?_, ?_⟩
  · have := Nat.findGreatest_le (P := Nat.Prime) (r - 1)
    omega
  · have := Nat.le_findGreatest hpr hp
    omega

lemma step_spec (r : ℕ) (hr : 3 ≤ r) : 1 ≤ step r ∧ step r < r := by
  obtain ⟨hp, hlt, h2⟩ := key r hr
  unfold step
  rw [if_pos hr]
  have hmod : r % prevPrime r = r - prevPrime r := by
    rw [Nat.mod_eq_sub_mod (le_of_lt hlt)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  omega

end V26A175073

open V26A175073 OMA.S_oeis_a175073 in
theorem OMA.solution : type_of% @OMA.S_oeis_a175073.main := by
  intro q hq
  have key2 : ∀ r, 1 ≤ r → ∃ k : ℕ, step^[k] r = 1 ∨ step^[k] r = 2 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr1
      by_cases h3 : 3 ≤ r
      · obtain ⟨h1, hlt⟩ := step_spec r h3
        obtain ⟨k, hk⟩ := ih (step r) hlt h1
        exact ⟨k + 1, hk⟩
      · refine ⟨0, ?_⟩
        show r = 1 ∨ r = 2
        omega
  exact key2 q hq.one_lt.le

import OMAStatements.S_mo_68351
import Mathlib

/-!
Disproof of the affirmative claim, at n = 43.

The 86 = 2 * 43 consecutive integers 14478292443584, ..., 14478292443669 each have a prime factor
at most 43, so none of them has least prime factor greater than 43. (This is the start of the
longest run for the first 14 primes, OEIS A049300(14); the run has length A048670(14) - 1 = 89,
so Jacobsthal's function of 43# exceeds 2 * 43.) The list `w` gives, for each offset i < 86, a
prime at most 43 dividing 14478292443584 + i; the kernel checks every entry.
-/

namespace OMA.MO68351Disproof

/-- A prime at most 43 dividing `14478292443584 + i`, for `i < 86`. -/
def w (i : ℕ) : ℕ :=
  [2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 19, 2, 17,
   2, 3, 2, 29, 2, 43, 2, 3, 2, 37, 2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 7,
   2, 3, 2, 17, 2, 19, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 31, 2, 3, 2, 5, 2, 13, 2, 3].getD i 2

theorem cover : ∀ i, i < 86 → 2 ≤ w i ∧ w i ≤ 43 ∧ (14478292443584 + i) % w i = 0 := by
  decide +kernel

theorem disproof_main : ¬ (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m →
    ∃ i : ℕ, i < 2 * n ∧ n < Nat.minFac (m + i)) := by
  intro h
  obtain ⟨i, hi, hlt⟩ := h 43 (by norm_num) 14478292443584 (by norm_num)
  obtain ⟨h1, h2, h3⟩ := cover i (by omega)
  have hle : Nat.minFac (14478292443584 + i) ≤ w i :=
    Nat.minFac_le_of_dvd h1 (Nat.dvd_of_mod_eq_zero h3)
  omega

end OMA.MO68351Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68351.main) := OMA.MO68351Disproof.disproof_main

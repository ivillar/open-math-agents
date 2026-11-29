import OMAStatements.S_oeis_a212339
import Mathlib

/-!
OEIS A212339. `shortBranches f` is the coefficient sequence of `F / D` with
`D = 1 - x - x^2 - 2 x^3 = (1 - 2x)(1 + x + x^2)`: its defining recursion says exactly
`mk (shortBranches f) * D = mk f`. Hence `Z = zeroMarks` satisfies `Z D = 1` and
`mk a * D = markedRoot = x (Z - S) Z` with `S = shortLeft`, so
`D^3 mk a = x (Z D - S D)(Z D) = x (1 - S D) = x^4 (5 + 4x + 4x^2)`.
-/

namespace OMA.A212339

open OMA.S_oeis_a212339 PowerSeries

lemma sb_mul (f : ℕ → ℚ) :
    mk (shortBranches f) * (1 - X - X ^ 2 - 2 * X ^ 3) = mk f := by
  have e : mk (shortBranches f) * (1 - X - X ^ 2 - 2 * X ^ 3) =
      mk (shortBranches f) - mk (shortBranches f) * X ^ 1 - mk (shortBranches f) * X ^ 2 -
        mk (shortBranches f) * X ^ 3 - mk (shortBranches f) * X ^ 3 := by ring
  rw [e]
  ext n
  simp only [map_sub, coeff_mk, coeff_mul_X_pow']
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> simp [shortBranches] <;> ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [if_pos (show 1 ≤ m + 3 by omega), if_pos (show 2 ≤ m + 3 by omega),
      if_pos (show 3 ≤ m + 3 by omega), show m + 3 - 1 = m + 2 by omega,
      show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, shortBranches]
    ring

lemma mk_coeff (φ : PowerSeries ℚ) : mk (fun n => coeff n φ) = φ := by
  ext n
  simp

end OMA.A212339

open OMA.S_oeis_a212339 OMA.A212339 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a212339.main := by
  have hZ : zeroMarks * (1 - X - X ^ 2 - 2 * X ^ 3) = 1 := by
    rw [zeroMarks, sb_mul]
    ext n
    simp [coeff_one]
  have ha : mk a * (1 - X - X ^ 2 - 2 * X ^ 3) = markedRoot := by
    rw [a, sb_mul, mk_coeff]
  calc (1 - 2 * X) ^ 3 * (1 + X + X ^ 2) ^ 3 * mk a
      = (1 - X - X ^ 2 - 2 * X ^ 3) ^ 2 * (mk a * (1 - X - X ^ 2 - 2 * X ^ 3)) := by ring
    _ = (1 - X - X ^ 2 - 2 * X ^ 3) ^ 2 * markedRoot := by rw [ha]
    _ = X * (zeroMarks * (1 - X - X ^ 2 - 2 * X ^ 3) -
          shortLeft * (1 - X - X ^ 2 - 2 * X ^ 3)) *
          (zeroMarks * (1 - X - X ^ 2 - 2 * X ^ 3)) := by
        rw [markedRoot]
        ring
    _ = X ^ 4 * (5 + 4 * X + 4 * X ^ 2) := by
        rw [hZ, shortLeft]
        ring

import OMAStatements.S_oeis_a263810
import Mathlib

/-!
OEIS A263810. If `p = tau(p) * phi(p-2) + 1` then `p - 1 = tau(p) * phi(p-2)`, a multiple of
`phi(p-2)` (primality is not even needed).
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a263810.main := by
  intro p _ h
  generalize hX : (Nat.divisors p).card * Nat.totient (p - 2) = X at h
  rw [show p - 1 = X by omega, ← hX]
  exact Dvd.intro_left _ rfl

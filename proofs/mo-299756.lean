import OMAStatements.S_mo_299756
import Mathlib

-- Problem: MO 299756 (deciding matrix squares vs quadratic residues): `m` is a square in `R`
-- iff `diag(m, 1)` is the square of a 2x2 matrix over `R`.
-- Upstream: statements/mo-299756.lean (declaration OMA.S_mo_299756.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! (⇒) `diag(x, 1)` squares to `diag(x², 1)`. (⇐) taking determinants of `X * X = diag(m, 1)`
gives `det X * det X = m`, since the determinant is multiplicative over a commutative ring. -/

namespace MO299756Aux

open OMA.S_mo_299756

theorem solve : ∀ {R : Type*} [CommRing R] (m : R),
    (∃ x : R, x * x = m) ↔
      ∃ X : Matrix (Fin 2) (Fin 2) R, X * X = diagMap m := by
  intro R _ m
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨!![x, 0; 0, 1], ?_⟩
    rw [diagMap, ← hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨X, hX⟩
    refine ⟨X.det, ?_⟩
    have h := congrArg Matrix.det hX
    rw [Matrix.det_mul, diagMap, Matrix.det_fin_two_of] at h
    simpa using h

end MO299756Aux

theorem OMA.solution : type_of% @OMA.S_mo_299756.main := MO299756Aux.solve

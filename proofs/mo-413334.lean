import OMAStatements.S_mo_413334
import Mathlib

-- Problem: MO 413334, a product on A × A compatible with conjugation exists iff conjugation by
-- units is trivial; it does not exist for 2×2 real matrices.
-- Upstream: formal-conjectures statements/mo-413334.lean:0 (declaration OMA.S_mo_413334.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! (⇒) Conjugate `w = e (b, u)` by itself: `w * w * w⁻¹ = w = e (b, u)` must equal
`e (u b u⁻¹, z)`, and `e` is injective, so `u b u⁻¹ = b`.
(⇐) Take the commutative group `Multiplicative (A × A)`: conjugation is trivial there.
For `2×2` real matrices the swap `P` (with `P² = 1`) conjugates `E₁₁` to `E₂₂ ≠ E₁₁`. -/

namespace MO413334Aux

open OMA.S_mo_413334

theorem forward (A : Type) [Ring A] (h : HasProduct A) :
    ∀ (u : Aˣ) (b : A), (u : A) * b * ((u⁻¹ : Aˣ) : A) = b := by
  intro u b
  obtain ⟨M, _, e, hM⟩ := h
  obtain ⟨w, hw, hconj⟩ := hM b u
  obtain ⟨z, hz⟩ := hconj b u
  rw [← hw, Units.mul_inv_cancel_right] at hz
  have h2 := e.injective (hw.symm.trans hz)
  exact (congrArg Prod.fst h2).symm

theorem conj_comm {G : Type} [CommMonoid G] (w : Gˣ) (x : G) : (w : G) * x * ((w⁻¹ : Gˣ) : G) = x := by
  rw [mul_comm (w : G) x, mul_assoc, Units.mul_inv, mul_one]

theorem backward (A : Type) [Ring A]
    (h : ∀ (u : Aˣ) (b : A), (u : A) * b * ((u⁻¹ : Aˣ) : A) = b) : HasProduct A := by
  refine ⟨Multiplicative (A × A), inferInstance, Multiplicative.ofAdd, ?_⟩
  intro a u
  refine ⟨toUnits (Multiplicative.ofAdd (a, (u : A))), rfl, ?_⟩
  intro b v
  refine ⟨v, ?_⟩
  rw [h u b]
  exact conj_comm _ _

theorem solve : (∀ (𝕜 A : Type) [RCLike 𝕜] [Ring A] [Algebra 𝕜 A],
    HasProduct A ↔ ∀ (u : Aˣ) (b : A), (u : A) * b * ((u⁻¹ : Aˣ) : A) = b) ∧
    ¬ HasProduct (Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨fun 𝕜 A _ _ _ => ⟨forward A, backward A⟩, fun h => ?_⟩
  have hP : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num
  have h1 := forward _ h ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], hP, hP⟩ !![1, 0; 0, 0]
  simp only [Units.inv_mk, Units.val_mk] at h1
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h1
  have h00 := congrFun (congrFun h1 0) 0
  norm_num at h00

end MO413334Aux

theorem OMA.solution : type_of% @OMA.S_mo_413334.main := MO413334Aux.solve

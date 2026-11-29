import OMAStatements.S_mo_225964
import Mathlib

-- Problem: MO 225964, a criterion for normality of an equalizer.
-- Upstream: formal-conjectures statements/mo-225964.lean:0 (declaration OMA.S_mo_225964.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For `x` in the equalizer, `a x a⁻¹` is in it iff `f a · f x · (f a)⁻¹ = g a · f x · (g a)⁻¹`
(using `g x = f x`), iff `(g a)⁻¹ f a` commutes with `f x`. -/

namespace MO225964Aux

theorem solve : ∀ (G H : Type) [Group G] [Group H] (f g : G →* H),
    (f.eqLocus g).Normal ↔
      ∀ a x : G, f x = g x → Commute ((g a)⁻¹ * f a) (f x) := by
  intro G H _ _ f g
  constructor
  · intro hN a x hx
    have h1 := hN.conj_mem x hx a
    have h2 : f (a * x * a⁻¹) = g (a * x * a⁻¹) := h1
    simp only [map_mul, map_inv] at h2
    rw [← hx] at h2
    unfold Commute SemiconjBy
    calc (g a)⁻¹ * f a * f x = (g a)⁻¹ * (f a * f x * (f a)⁻¹) * f a := by group
      _ = (g a)⁻¹ * (g a * f x * (g a)⁻¹) * f a := by rw [h2]
      _ = f x * ((g a)⁻¹ * f a) := by group
  · intro h
    refine ⟨fun x hx a => ?_⟩
    have hx' : f x = g x := hx
    show f (a * x * a⁻¹) = g (a * x * a⁻¹)
    have hc := h a x hx'
    unfold Commute SemiconjBy at hc
    simp only [map_mul, map_inv]
    rw [← hx']
    calc f a * f x * (f a)⁻¹ = g a * ((g a)⁻¹ * f a * f x) * (f a)⁻¹ := by group
      _ = g a * (f x * ((g a)⁻¹ * f a)) * (f a)⁻¹ := by rw [hc]
      _ = g a * f x * (g a)⁻¹ := by group

end MO225964Aux

theorem OMA.solution : type_of% @OMA.S_mo_225964.main := MO225964Aux.solve

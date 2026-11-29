import OMAStatements.S_mo_182145
import Mathlib

-- Problem: MO 182145, a group with a faithful character into some field kˣ but none into ℂˣ.
-- Upstream: statements/mo-182145.lean (declaration OMA.S_mo_182145.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! First part: `zpowersHom`. Second part: take `k = Frac(ℚ[X_s : s ⊆ ℂ])` and `G = kˣ` with the
identity character. The variables `X_s` give an injection `Set ℂ → kˣ`, so an injective
`kˣ →* ℂˣ` would give an injection `Set ℂ → ℂ`, contradicting Cantor's theorem. -/

namespace MO182145Aux

open OMA.S_mo_182145

abbrev K : Type := FractionRing (MvPolynomial (Set ℂ) ℚ)

theorem var_ne_zero (s : Set ℂ) :
    algebraMap (MvPolynomial (Set ℂ) ℚ) K (MvPolynomial.X s) ≠ 0 := by
  intro h
  have h2 : (MvPolynomial.X s : MvPolynomial (Set ℂ) ℚ) = 0 :=
    (IsFractionRing.injective (MvPolynomial (Set ℂ) ℚ) K) (by rw [h, map_zero])
  exact MvPolynomial.X_ne_zero s h2

noncomputable def u (s : Set ℂ) : Kˣ := Units.mk0 _ (var_ne_zero s)

theorem u_injective : Function.Injective u := by
  intro s t h
  have h1 : algebraMap (MvPolynomial (Set ℂ) ℚ) K (MvPolynomial.X s) =
      algebraMap (MvPolynomial (Set ℂ) ℚ) K (MvPolynomial.X t) := by
    have := congrArg (fun v : Kˣ => (v : K)) h
    simpa [u] using this
  have h2 := (IsFractionRing.injective (MvPolynomial (Set ℂ) ℚ) K) h1
  exact MvPolynomial.X_injective h2

theorem solve : (∀ (k : Type) [Field k], ∃ e : kˣ ≃ (Multiplicative ℤ →* kˣ),
      ∀ a n, e a n = a ^ n.toAdd) ∧
    ∃ (k : Type) (hk : Field k), letI := hk
      ∃ (G : Type) (hG : Group G), letI := hG
        (∃ χ : G →* kˣ, Function.Injective χ) ∧ noFaithfulComplex G := by
  refine ⟨fun k _ => ⟨zpowersHom kˣ, fun a n => by first | rfl | exact zpowersHom_apply _ a n | simp [zpowersHom_apply]⟩, ?_⟩
  refine ⟨K, inferInstance, Kˣ, inferInstance, ⟨MonoidHom.id _, Function.injective_id⟩, ?_⟩
  intro χ hχ
  have hf : Function.Injective (fun s : Set ℂ => ((χ (u s) : ℂˣ) : ℂ)) := by
    intro s t h
    exact u_injective (hχ (Units.ext h))
  exact Function.cantor_injective _ hf

end MO182145Aux

theorem OMA.solution : type_of% @OMA.S_mo_182145.main := MO182145Aux.solve

import OMAStatements.S_mo_368060

-- Problem: mo-368060, a nonzero combination of powers of distinct unimodular numbers does not
-- tend to 0.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Let u_n = (c_j α_j^n)_j and V the transposed Vandermonde matrix of the α_j, which is invertible
-- because the α_j are distinct. Then V u_n is the vector (s_n, s_{n+1}, ..., s_{n+m-1}) of
-- consecutive values of s_n = Σ_j c_j α_j^n. If s_n → 0 then V u_n → 0, so u_n = V⁻¹ (V u_n) → 0
-- by continuity. But |c_j α_j^n| = |c_j| for every n, which is nonzero for some j.

namespace MO368060Aux

open Filter Topology

theorem main' (m : ℕ) (c α : Fin m → ℂ) (hinj : Function.Injective α)
    (hnorm : ∀ j, ‖α j‖ = 1) (hc : ∃ j, c j ≠ 0) :
    ¬ Tendsto (fun n : ℕ => ∑ j, c j * α j ^ n) atTop (𝓝 0) := by
  obtain ⟨j0, hj0⟩ := hc
  intro hT
  set V : Matrix (Fin m) (Fin m) ℂ := (Matrix.vandermonde α).transpose with hV
  have hdet : V.det ≠ 0 := by
    rw [hV, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  set u : ℕ → Fin m → ℂ := fun n j => c j * α j ^ n with hu
  have hw : ∀ n, V.mulVec (u n) = fun i : Fin m => ∑ j, c j * α j ^ (n + (i : ℕ)) := by
    intro n
    funext i
    simp only [hV, hu, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  have hwT : Tendsto (fun n => V.mulVec (u n)) atTop (𝓝 0) := by
    rw [show (fun n => V.mulVec (u n)) = fun n => fun i : Fin m => ∑ j, c j * α j ^ (n + (i : ℕ))
      from funext hw]
    rw [tendsto_pi_nhds]
    intro i
    exact hT.comp (tendsto_add_atTop_nat (i : ℕ))
  have hcont : Continuous (fun w : Fin m → ℂ => V⁻¹.mulVec w) :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hlim := (hcont.tendsto 0).comp hwT
  rw [Matrix.mulVec_zero] at hlim
  have hinv : ∀ n, V⁻¹.mulVec (V.mulVec (u n)) = u n := by
    intro n
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hut : Tendsto u atTop (𝓝 0) := by
    have e : ((fun w : Fin m → ℂ => V⁻¹.mulVec w) ∘ fun n => V.mulVec (u n)) = u := by
      funext n
      exact hinv n
    rw [e] at hlim
    exact hlim
  have hj : Tendsto (fun n => u n j0) atTop (𝓝 0) := (tendsto_pi_nhds.mp hut) j0
  have hn : Tendsto (fun n => ‖u n j0‖) atTop (𝓝 0) := by
    simpa using hj.norm
  have hconst : ∀ n, ‖u n j0‖ = ‖c j0‖ := by
    intro n
    simp [hu, norm_mul, norm_pow, hnorm]
  simp only [hconst] at hn
  have h0 : ‖c j0‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hn
  exact hj0 (norm_eq_zero.mp h0)

end MO368060Aux

theorem OMA.solution : type_of% @OMA.S_mo_368060.main :=
  fun m c α hinj hnorm hc => MO368060Aux.main' m c α hinj hnorm hc

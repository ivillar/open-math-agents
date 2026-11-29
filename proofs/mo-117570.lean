import OMAStatements.S_mo_117570

-- Problem: mo-117570, a binary operation making T = {x : x^3 = x} a group.
-- Upstream: formal-conjectures statements/mo-117570.lean:0 (declaration OMA.S_mo_117570.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `T` is nonempty (it contains 0), and every nonempty type carries a group structure: a finite
one is in bijection with `Fin n`, `n ≥ 1` (an additive group, made multiplicative), and an
infinite one with the free group on itself, which has the same cardinality `max #α ℵ₀ = #α`.
Transport the structure along the bijection. -/

namespace MO117570Aux

theorem group_of_nonempty (α : Type) [Nonempty α] : Nonempty (Group α) := by
  rcases finite_or_infinite α with hα | hα
  · haveI : NeZero (Nat.card α) := ⟨Nat.card_pos.ne'⟩
    let e : α ≃ Multiplicative (Fin (Nat.card α)) :=
      (Finite.equivFin α).trans Multiplicative.ofAdd
    exact ⟨e.group⟩
  · have h : Cardinal.mk α = Cardinal.mk (FreeGroup α) := by
      rw [Cardinal.mk_freeGroup, max_eq_left (Cardinal.aleph0_le_mk α)]
    obtain ⟨e⟩ := Cardinal.eq.1 h
    exact ⟨e.group⟩

theorem solve : ∀ (R : Type) [CommRing R] [Nontrivial R],
    Nonempty (Group {x : R // x ^ 3 = x}) := by
  intro R _ _
  haveI : Nonempty {x : R // x ^ 3 = x} := ⟨⟨0, by simp⟩⟩
  exact group_of_nonempty _

end MO117570Aux

theorem OMA.solution : type_of% @OMA.S_mo_117570.main := MO117570Aux.solve

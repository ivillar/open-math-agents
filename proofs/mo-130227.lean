import OMAStatements.S_mo_130227
import Mathlib

/-!
The answer is no, already for `d = 3`. Take `p = 0` and let `X` consist of the 13 points
listed in `X3` below: it misses `0` and contains exactly one point of each pair `{v, -v}`,
`v ≠ 0`, yet every affine hyperplane `a · x = b` (`a ≠ 0`) has a point outside `X`.
Both facts are finite checks over `(ZMod 3)^3`, done by kernel `decide`.
-/

namespace OMA.MO130227

/-- The 13-point set: one point from each of the 13 pairs `{v, -v}` with `v ≠ 0`. -/
def X3 : Finset (Fin 3 → ZMod 3) :=
  {![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2],
   ![1, 1, 0], ![1, 1, 1], ![1, 1, 2], ![1, 2, 0], ![1, 2, 1], ![2, 1, 1]}

theorem zero_not_mem : (0 : Fin 3 → ZMod 3) ∉ X3 := by decide +kernel

theorem pairs : ∀ v : Fin 3 → ZMod 3, v ≠ 0 → (v ∈ X3 ↔ -v ∉ X3) := by decide +kernel

theorem no_hyp : ∀ a : Fin 3 → ZMod 3, a ≠ 0 → ∀ b : ZMod 3,
    ∃ x : Fin 3 → ZMod 3, (∑ i, a i * x i) = b ∧ x ∉ X3 := by decide +kernel

end OMA.MO130227

open OMA.MO130227 in
theorem OMA.solution : type_of% @OMA.S_mo_130227.main := by
  intro h
  have h1 : (0 : Fin 3 → ZMod 3) ∉ ((X3 : Finset (Fin 3 → ZMod 3)) : Set (Fin 3 → ZMod 3)) := by
    rw [Finset.mem_coe]; exact zero_not_mem
  have h2 : ∀ v : Fin 3 → ZMod 3, v ≠ 0 →
      ((0 : Fin 3 → ZMod 3) + v ∈ ((X3 : Finset (Fin 3 → ZMod 3)) : Set (Fin 3 → ZMod 3)) ↔
        (0 : Fin 3 → ZMod 3) - v ∉ ((X3 : Finset (Fin 3 → ZMod 3)) : Set (Fin 3 → ZMod 3))) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_coe, zero_add, zero_sub]
    exact pairs v hv
  obtain ⟨a, b, ha, hab⟩ := h 3 (by norm_num) 0 _ h1 h2
  obtain ⟨x, hx1, hx2⟩ := no_hyp a ha b
  exact hx2 (Finset.mem_coe.mp (hab x hx1))

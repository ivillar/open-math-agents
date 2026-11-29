import Mathlib

/-!
# Solvable groups in which all subgroups are supplemented

Source: https://mathoverflow.net/questions/128930
Status: solved

Let $G$ be a solvable group in which every non-trivial subgroup $H$ is supplemented
(i.e. $G = HK$ for some proper subgroup $K < G$). Suppose further that $G$ has a maximal
subgroup $M$ having only finitely many supplements in $G$. Must $G$ be finite?
-/

namespace OMA.S_mo_128930

def IsSupplement {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  K ≠ ⊤ ∧ ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k

theorem main :
    ∀ (G : Type) [Group G], Group.IsSolvable G →
      (∀ H : Subgroup G, H ≠ ⊥ → ∃ K : Subgroup G, IsSupplement H K) →
      ∀ M : Subgroup G, IsCoatom M →
        { K : Subgroup G | IsSupplement M K }.Finite →
        Finite G := by
  sorry

end OMA.S_mo_128930

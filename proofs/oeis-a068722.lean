import OMAStatements.S_oeis_a068722

/-!
Disproof of Zumkeller's conjecture for A068722 at n = 1. The zero flow, the unit circulation around the four
upper-left cells in both directions and the unit circulation around the four upper-right cells are four
different flows with velocities in -1..1, so a(1) >= 4 > 3. But A255437(3) = 3 = 2*1+1, so 3 occurs at the
position 3 < a(1), against the second part of the conjecture.
-/

namespace OMA.A068722Aux

open OMA.S_oeis_a068722

abbrev H := Fin 3 → Fin 2 → Fin (2 * 1 + 1)
abbrev V := Fin 2 → Fin 3 → Fin (2 * 1 + 1)

def h0 : H := ![![1, 1], ![1, 1], ![1, 1]]
def v0 : V := ![![1, 1, 1], ![1, 1, 1]]
def h1 : H := ![![2, 1], ![0, 1], ![1, 1]]
def v1 : V := ![![0, 2, 1], ![1, 1, 1]]
def h2 : H := ![![0, 1], ![2, 1], ![1, 1]]
def v2 : V := ![![2, 0, 1], ![1, 1, 1]]
def h3 : H := ![![1, 2], ![1, 0], ![1, 1]]
def v3 : V := ![![1, 0, 2], ![1, 1, 1]]

theorem f0 : IsFlow 1 h0 v0 := by unfold IsFlow; decide
theorem f1 : IsFlow 1 h1 v1 := by unfold IsFlow; decide
theorem f2 : IsFlow 1 h2 v2 := by unfold IsFlow; decide
theorem f3 : IsFlow 1 h3 v3 := by unfold IsFlow; decide

/-- Four different flows. -/
def fl : Fin 4 → {p : H × V // IsFlow 1 p.1 p.2} :=
  ![⟨(h0, v0), f0⟩, ⟨(h1, v1), f1⟩, ⟨(h2, v2), f2⟩, ⟨(h3, v3), f3⟩]

theorem fl_inj : Function.Injective fl := by decide

theorem a1 : 4 ≤ a 1 := by
  have := Nat.card_le_card_of_injective fl fl_inj
  simpa [a] using this

theorem t3 : A255437 3 = 2 * 1 + 1 := by decide

end OMA.A068722Aux

open OMA.S_oeis_a068722 OMA.A068722Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068722.main) := by
  intro h
  exact (h 1).2 3 (by norm_num) (by have := a1; omega) t3

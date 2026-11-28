import OMAStatements.S_oeis_a267447

-- Problem: oeis-a267447, Mathar's conjecture a(n) = A071051(n) for n > 0.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Rule 129 outputs the complement of Rule 126 on every neighbourhood, and Rule 126 is invariant
-- under complementing its three inputs. Both automata start from the same row, so after one step
-- the Rule 129 row is the complement of the Rule 126 row, and by induction this persists:
-- Rule129(not x) = not Rule126(not x) = not Rule126(x). Hence for n > 0 the OFF cells of Rule 129
-- in positions -n..n are exactly the ON cells of Rule 126 there.

namespace A267447Aux

open OMA.S_oeis_a267447

theorem rule_flip : ∀ l c r : Bool, ruleOut 129 l c r = !ruleOut 126 l c r := by decide

theorem rule_symm : ∀ l c r : Bool, ruleOut 126 (!l) (!c) (!r) = ruleOut 126 l c r := by decide

theorem cell_flip : ∀ t : ℕ, ∀ i : ℤ, cell 129 (t + 1) i = !cell 126 (t + 1) i
  | 0 => fun i => by
    show ruleOut 129 (cell 129 0 (i - 1)) (cell 129 0 i) (cell 129 0 (i + 1)) =
      !ruleOut 126 (cell 126 0 (i - 1)) (cell 126 0 i) (cell 126 0 (i + 1))
    rw [rule_flip]
    rfl
  | t + 1 => fun i => by
    show ruleOut 129 (cell 129 (t + 1) (i - 1)) (cell 129 (t + 1) i) (cell 129 (t + 1) (i + 1)) =
      !ruleOut 126 (cell 126 (t + 1) (i - 1)) (cell 126 (t + 1) i) (cell 126 (t + 1) (i + 1))
    rw [cell_flip t (i - 1), cell_flip t i, cell_flip t (i + 1), rule_flip, rule_symm]

theorem flip_if : ∀ b : Bool, (if (!b) = true then (0 : ℕ) else 1) = (if b = true then 1 else 0) := by
  decide

theorem main' (n : ℕ) (hn : 0 < n) : a n = A071051 n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  unfold a A071051 offCount onCount
  apply Finset.sum_congr rfl
  intro j _
  rw [cell_flip t]
  exact flip_if _

end A267447Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a267447.main :=
  fun n hn => A267447Aux.main' n hn

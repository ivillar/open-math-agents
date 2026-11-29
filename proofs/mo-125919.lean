import OMAStatements.S_mo_125919
import Mathlib

-- Problem: MO 125919, counting 0-1 matrices without null rows or columns.
-- Upstream: formal-conjectures statements/mo-125919.lean:0 (declaration OMA.S_mo_125919.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Inclusion-exclusion over the columns: with `S j` the matrices whose column `j` is null and
`F` the indicator of "no null row", Mathlib's `Finset.inclusion_exclusion_sum_inf_compl` gives
`count m n = ∑_{t ⊆ columns} (-1)^|t| #{no null row, columns in t null}`; the latter set is a
product of `m` copies of the nonzero rows vanishing on `t`, which has `2^(n-|t|) - 1` elements.
Grouping the subsets `t` by size gives the binomial coefficients. -/

namespace MO125919Aux

open Finset OMA.S_mo_125919

theorem card_zeroOn (n : ℕ) (t : Finset (Fin n)) :
    #({r : Fin n → Bool | ∀ j ∈ t, r j = false} : Finset (Fin n → Bool)) = 2 ^ (n - #t) := by
  classical
  have h : ({r : Fin n → Bool | ∀ j ∈ t, r j = false} : Finset (Fin n → Bool)) =
      Fintype.piFinset (fun j => ({b : Bool | j ∈ t → b = false} : Finset Bool)) := by
    ext r
    simp [Fintype.mem_piFinset]
  have h2 : ∀ j : Fin n, #({b : Bool | j ∈ t → b = false} : Finset Bool) =
      if j ∈ t then 1 else 2 := by
    intro j
    by_cases hj : j ∈ t <;> simp [hj] <;> decide
  have h3 : ({j : Fin n | ¬ j ∈ t} : Finset (Fin n)) = tᶜ := by
    ext j
    simp
  rw [h, Fintype.card_piFinset, Finset.prod_congr rfl (fun j _ => h2 j), Finset.prod_ite,
    prod_const_one, one_mul, prod_const, h3, card_compl, Fintype.card_fin]

theorem card_rowSet (n : ℕ) (t : Finset (Fin n)) :
    #({r : Fin n → Bool | (∃ j, r j = true) ∧ ∀ j ∈ t, r j = false} :
      Finset (Fin n → Bool)) = 2 ^ (n - #t) - 1 := by
  classical
  have h : ({r : Fin n → Bool | (∃ j, r j = true) ∧ ∀ j ∈ t, r j = false} :
      Finset (Fin n → Bool)) =
      ({r : Fin n → Bool | ∀ j ∈ t, r j = false} : Finset (Fin n → Bool)).erase
        (fun _ => false) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨⟨j, hj⟩, h⟩
      refine ⟨fun h0 => ?_, h⟩
      rw [h0] at hj
      simp at hj
    · rintro ⟨h0, h⟩
      refine ⟨?_, h⟩
      by_contra hne
      push Not at hne
      exact h0 (funext fun j => by simpa using hne j)
  rw [h, card_erase_of_mem (by simp), card_zeroOn]

theorem card_cols (m n : ℕ) (t : Finset (Fin n)) :
    #({A : Fin m → Fin n → Bool | (∀ i, ∃ j, A i j = true) ∧ ∀ j ∈ t, ∀ i, A i j = false} :
      Finset (Fin m → Fin n → Bool)) = (2 ^ (n - #t) - 1) ^ m := by
  classical
  have h : ({A : Fin m → Fin n → Bool | (∀ i, ∃ j, A i j = true) ∧
      ∀ j ∈ t, ∀ i, A i j = false} : Finset (Fin m → Fin n → Bool)) =
      Fintype.piFinset (fun _ : Fin m =>
        ({r : Fin n → Bool | (∃ j, r j = true) ∧ ∀ j ∈ t, r j = false} :
          Finset (Fin n → Bool))) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, fun j hj => h2 j hj i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun j hj i => (h i).2 j hj⟩
  rw [h, Fintype.card_piFinset_const, card_rowSet]

/-- Matrices whose column `j` is null. -/
def S (m n : ℕ) (j : Fin n) : Finset (Fin m → Fin n → Bool) := {A | ∀ i, A i j = false}

/-- Indicator of "no null row". -/
def F (m n : ℕ) (A : Fin m → Fin n → Bool) : ℤ := if ∀ i, ∃ j, A i j = true then 1 else 0

theorem solve : ∀ m n : ℕ, (count m n : ℤ) =
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℤ) * (2 ^ (n - k) - 1) ^ m := by
  intro m n
  classical
  have IE := inclusion_exclusion_sum_inf_compl (univ : Finset (Fin n)) (S m n) (F m n)
  have hL : (count m n : ℤ) = ∑ a ∈ univ.inf (fun i => (S m n i)ᶜ), F m n a := by
    unfold F
    rw [sum_boole]
    congr 1
    unfold count
    congr 1
    ext A
    simp only [mem_filter, mem_inf, mem_compl, mem_univ, true_and, true_implies, S]
    constructor
    · rintro ⟨hrow, hcol⟩
      refine ⟨fun j => ?_, hrow⟩
      push Not
      obtain ⟨i, hi⟩ := hcol j
      exact ⟨i, by simp [hi]⟩
    · rintro ⟨h1, hrow⟩
      refine ⟨hrow, fun j => ?_⟩
      have := h1 j
      push Not at this
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by simpa using hi⟩
  rw [hL, IE]
  have hR : ∀ t ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ #t • ∑ a ∈ t.inf (S m n), F m n a =
        (-1 : ℤ) ^ #t * (((2 ^ (n - #t) - 1) ^ m : ℕ) : ℤ) := by
    intro t _
    unfold F
    rw [sum_boole, smul_eq_mul, ← card_cols m n t]
    congr 3
    ext A
    simp only [mem_filter, mem_inf, mem_univ, true_and, S]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
  rw [Finset.sum_congr rfl hR]
  refine (sum_powerset_apply_card
    (fun k : ℕ => (-1 : ℤ) ^ k * (((2 ^ (n - k) - 1) ^ m : ℕ) : ℤ))).trans ?_
  rw [card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [nsmul_eq_mul]
  rw [Nat.cast_pow, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  ring

end MO125919Aux

theorem OMA.solution : type_of% @OMA.S_mo_125919.main := MO125919Aux.solve

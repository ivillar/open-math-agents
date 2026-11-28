import OMAStatements.S_oeis_a212855

/-!
Proof of the column recurrences of A212855 for k = 1..5.

For an array x let CR(x) be its set of column rises (positions j, with j + 1 < k, such that column j+1 is
greater than column j in all rows), and Asc(σ) the ascent set of a permutation σ. Prepending a row σ gives
CR = Asc(σ) ∩ CR, so the number of arrays with n rows whose column-rise set contains S is N(S)^n when S is a
set of positions (N(S) = the number of permutations whose ascent set contains S), and 0 otherwise; for n = 0
the empty array has every position as a column rise. Inclusion-exclusion (the alternating sum over the subsets
of CR(x) is 1 if CR(x) is empty and 0 otherwise) gives T(n, k) = Sum_S (-1)^|S| N(S)^n over the sets S of
positions. For each k <= 5 the values N(S) are computed by the kernel and are roots of the characteristic
polynomial of the recurrence, so each term of the sum satisfies the recurrence.
-/

namespace OMA.A212855Aux

open OMA.S_oeis_a212855

/-- The positions j with j + 1 < k. -/
def Pos (k : ℕ) : Finset (Fin k) := Finset.univ.filter (fun j => j.val + 1 < k)

/-- The ascent set of a permutation. -/
def Asc (k : ℕ) (σ : Equiv.Perm (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun j => if h : j.val + 1 < k then σ j < σ ⟨j.val + 1, h⟩ else False)

/-- The column rises of an array. -/
def CR (k : ℕ) {n : ℕ} (x : Fin n → Equiv.Perm (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun j => if h : j.val + 1 < k then ∀ i, x i j < x i ⟨j.val + 1, h⟩ else False)

/-- The number of permutations whose ascent set contains S. -/
def N (k : ℕ) (S : Finset (Fin k)) : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => S ⊆ Asc k σ)).card

theorem CR_zero (k : ℕ) (x : Fin 0 → Equiv.Perm (Fin k)) : CR k x = Pos k := by
  ext j
  by_cases h : j.val + 1 < k <;> simp [CR, Pos, h]

theorem CR_cons (k n : ℕ) (σ : Equiv.Perm (Fin k)) (y : Fin n → Equiv.Perm (Fin k)) :
    CR k (Fin.cons σ y : Fin (n + 1) → Equiv.Perm (Fin k)) = Asc k σ ∩ CR k y := by
  ext j
  by_cases h : j.val + 1 < k <;> simp [CR, Asc, h, Fin.forall_fin_succ]

theorem cond_iff (k n : ℕ) (x : Fin n → Equiv.Perm (Fin k)) :
    (∀ j : ℕ, ∀ hj : j + 1 < k, ¬ ∀ i, x i ⟨j, by omega⟩ < x i ⟨j + 1, hj⟩) ↔ CR k x = ∅ := by
  constructor
  · intro hc
    ext j
    simp only [CR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    split_ifs with h
    · exact hc j.val h
    · exact id
  · intro hc j hj hall
    have hm : (⟨j, by omega⟩ : Fin k) ∈ CR k x := by
      simp only [CR, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dif_pos hj]
      exact hall
    rw [hc] at hm
    simp at hm

theorem gcount (k n : ℕ) (S : Finset (Fin k)) :
    ((Finset.univ.filter (fun x : Fin n → Equiv.Perm (Fin k) => S ⊆ CR k x)).card : ℤ) =
      if S ⊆ Pos k then (N k S : ℤ) ^ n else 0 := by
  induction n with
  | zero =>
    by_cases hS : S ⊆ Pos k <;> simp [CR_zero, hS]
  | succ n ih =>
    have e : (Finset.univ.filter (fun x : Fin (n + 1) → Equiv.Perm (Fin k) => S ⊆ CR k x)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => S ⊆ Asc k σ)).card *
          (Finset.univ.filter (fun y : Fin n → Equiv.Perm (Fin k) => S ⊆ CR k y)).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_mul_sum,
        ← (Fin.consEquiv (fun _ : Fin (n + 1) => Equiv.Perm (Fin k))).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [show (Fin.consEquiv (fun _ : Fin (n + 1) => Equiv.Perm (Fin k))) (σ, y) =
        (Fin.cons σ y : Fin (n + 1) → Equiv.Perm (Fin k)) from rfl, CR_cons]
      by_cases h1 : S ⊆ Asc k σ <;> by_cases h2 : S ⊆ CR k y <;> simp [h1, h2, Finset.subset_inter_iff]
    rw [e]
    push_cast
    rw [ih]
    change (N k S : ℤ) * _ = _
    by_cases hS : S ⊆ Pos k
    · rw [if_pos hS, if_pos hS]
      ring
    · rw [if_neg hS, if_neg hS]
      ring

theorem incl_excl (k n : ℕ) : (T n k : ℤ) =
    ∑ S : Finset (Fin k), (-1 : ℤ) ^ S.card * (if S ⊆ Pos k then (N k S : ℤ) ^ n else 0) := by
  have h1 : T n k = (Finset.univ.filter (fun x : Fin n → Equiv.Perm (Fin k) => CR k x = ∅)).card := by
    unfold T
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun x => cond_iff k n x)), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have h2 : ∀ x : Fin n → Equiv.Perm (Fin k), (if CR k x = ∅ then (1 : ℤ) else 0) =
      ∑ S : Finset (Fin k), if S ⊆ CR k x then (-1 : ℤ) ^ S.card else 0 := by
    intro x
    rw [← Finset.sum_powerset_neg_one_pow_card, ← Finset.sum_filter]
    congr 1
    ext S
    simp
  rw [h1, Finset.card_filter]
  push_cast
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, ← gcount, nsmul_eq_mul, mul_comm]

theorem hp1 : ∀ S : Finset (Fin 1), S ⊆ Pos 1 → (N 1 S : ℤ) - 1 = 0 := by decide +kernel

theorem hp2 : ∀ S : Finset (Fin 2), S ⊆ Pos 2 → (N 2 S : ℤ) ^ 2 - 3 * N 2 S + 2 = 0 := by decide +kernel

theorem hp3 : ∀ S : Finset (Fin 3), S ⊆ Pos 3 →
    (N 3 S : ℤ) ^ 3 - 10 * (N 3 S) ^ 2 + 27 * N 3 S - 18 = 0 := by decide +kernel

theorem hp4 : ∀ S : Finset (Fin 4), S ⊆ Pos 4 →
    (N 4 S : ℤ) ^ 5 - 47 * (N 4 S) ^ 4 + 718 * (N 4 S) ^ 3 - 4416 * (N 4 S) ^ 2 + 10656 * N 4 S - 6912 = 0 := by
  decide +kernel

theorem hp5 : ∀ S : Finset (Fin 5), S ⊆ Pos 5 →
    (N 5 S : ℤ) ^ 7 - 246 * (N 5 S) ^ 6 + 20545 * (N 5 S) ^ 5 - 751800 * (N 5 S) ^ 4 +
      12911500 * (N 5 S) ^ 3 - 100380000 * (N 5 S) ^ 2 + 304200000 * N 5 S - 216000000 = 0 := by
  decide +kernel

/-- The terms of the inclusion-exclusion sum. -/
def F (k n : ℕ) (S : Finset (Fin k)) : ℤ := (-1 : ℤ) ^ S.card * (if S ⊆ Pos k then (N k S : ℤ) ^ n else 0)

theorem TF (k n : ℕ) : (T n k : ℤ) = ∑ S, F k n S := incl_excl k n

theorem col1 (n : ℕ) (hn : 2 ≤ n) : (T n 1 : ℤ) = T (n - 1) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, TF, TF]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  unfold F
  by_cases h : S ⊆ Pos 1
  · rw [if_pos h, if_pos h]
    linear_combination ((-1 : ℤ) ^ S.card * (N 1 S : ℤ) ^ (m + 1)) * hp1 S h
  · rw [if_neg h, if_neg h]

theorem col2 (n : ℕ) (hn : 3 ≤ n) : (T n 2 : ℤ) = 3 * T (n - 1) 2 - 2 * T (n - 2) 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, TF, TF, TF]
  have key : ∀ S : Finset (Fin 2), F 2 (m + 3) S = 3 * F 2 (m + 2) S - 2 * F 2 (m + 1) S := by
    intro S
    unfold F
    by_cases h : S ⊆ Pos 2
    · simp only [if_pos h]
      linear_combination ((-1 : ℤ) ^ S.card * (N 2 S : ℤ) ^ (m + 1)) * hp2 S h
    · simp [if_neg h]
  rw [Finset.sum_congr rfl (fun S _ => key S)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem col3 (n : ℕ) (hn : 4 ≤ n) :
    (T n 3 : ℤ) = 10 * T (n - 1) 3 - 27 * T (n - 2) 3 + 18 * T (n - 3) 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
    TF, TF, TF, TF]
  have key : ∀ S : Finset (Fin 3),
      F 3 (m + 4) S = 10 * F 3 (m + 3) S - 27 * F 3 (m + 2) S + 18 * F 3 (m + 1) S := by
    intro S
    unfold F
    by_cases h : S ⊆ Pos 3
    · simp only [if_pos h]
      linear_combination ((-1 : ℤ) ^ S.card * (N 3 S : ℤ) ^ (m + 1)) * hp3 S h
    · simp [if_neg h]
  rw [Finset.sum_congr rfl (fun S _ => key S)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem col4 (n : ℕ) (hn : 6 ≤ n) :
    (T n 4 : ℤ) = 47 * T (n - 1) 4 - 718 * T (n - 2) 4 + 4416 * T (n - 3) 4 -
      10656 * T (n - 4) 4 + 6912 * T (n - 5) 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega,
    show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, TF, TF, TF, TF, TF, TF]
  have key : ∀ S : Finset (Fin 4),
      F 4 (m + 6) S = 47 * F 4 (m + 5) S - 718 * F 4 (m + 4) S + 4416 * F 4 (m + 3) S -
        10656 * F 4 (m + 2) S + 6912 * F 4 (m + 1) S := by
    intro S
    unfold F
    by_cases h : S ⊆ Pos 4
    · simp only [if_pos h]
      linear_combination ((-1 : ℤ) ^ S.card * (N 4 S : ℤ) ^ (m + 1)) * hp4 S h
    · simp [if_neg h]
  rw [Finset.sum_congr rfl (fun S _ => key S)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem col5 (n : ℕ) (hn : 8 ≤ n) :
    (T n 5 : ℤ) = 246 * T (n - 1) 5 - 20545 * T (n - 2) 5 + 751800 * T (n - 3) 5 -
      12911500 * T (n - 4) 5 + 100380000 * T (n - 5) 5 - 304200000 * T (n - 6) 5 +
      216000000 * T (n - 7) 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega,
    show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
    show m + 8 - 7 = m + 1 by omega, TF, TF, TF, TF, TF, TF, TF, TF]
  have key : ∀ S : Finset (Fin 5),
      F 5 (m + 8) S = 246 * F 5 (m + 7) S - 20545 * F 5 (m + 6) S + 751800 * F 5 (m + 5) S -
        12911500 * F 5 (m + 4) S + 100380000 * F 5 (m + 3) S - 304200000 * F 5 (m + 2) S +
        216000000 * F 5 (m + 1) S := by
    intro S
    unfold F
    by_cases h : S ⊆ Pos 5
    · simp only [if_pos h]
      linear_combination ((-1 : ℤ) ^ S.card * (N 5 S : ℤ) ^ (m + 1)) * hp5 S h
    · simp [if_neg h]
  rw [Finset.sum_congr rfl (fun S _ => key S)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

end OMA.A212855Aux

open OMA.S_oeis_a212855 OMA.A212855Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a212855.main :=
  ⟨col1, col2, col3, col4, col5⟩

import OMAStatements.S_arxiv_2307_00545
import Mathlib

/-!
arXiv 2307.00545, Proposition 3.1. Write `S(n) = ∑_{l=1}^n p_l ≤ 1`; for `n ≥ k` the renewal
equation only involves `l ≤ k`, so `u_n = ∑_{l=1}^k p_l u_{n-l}` is a convex combination.
* `0 ≤ u_n ≤ 1` by strong induction.
* For `n > k`, `u_n ≤ max(u_1, ..., u_k)` by induction (all indices `n - l ≥ 1`).
* For `n ≥ k`, `u_n ≥ min(u_1, ..., u_{k-1})` by induction, the term `l = n = k` using `u_0 = 1`.
* If `u_n = 1` with `n ≥ 1` minimal, then `∑ p_l (1 - u_{n-l}) = S(n) - 1 ≤ 0` forces
  `p_l = 0` for `l < n` and then `p_n = 1`; conversely `p_j = 1` gives `u_j = p_j u_0 = 1`.
* If `u_n = 0` with `n ≥ 1` minimal, the term `p_1 u_{n-1}` vanishes with `u_{n-1} > 0`;
  conversely `u_1 = p_1`.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00545.main := by
  intro k hk p hp0 hp1 hpk u hu0 hrec
  have hsum_le : ∀ n, ∑ l ∈ Icc 1 n, p l ≤ 1 := by
    intro n
    rcases le_or_gt n k with h | h
    · rw [← hp1]
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun x _ _ => hp0 x)
    · rw [← sum_subset (Icc_subset_Icc le_rfl h.le) (fun x hx hx' => hpk x (by
        simp only [mem_Icc, not_and, not_le] at hx hx'; omega)), hp1]
  have hrec' : ∀ n, k ≤ n → u n = ∑ l ∈ Icc 1 k, p l * u (n - l) := by
    intro n hkn
    rw [hrec n (by omega), ← sum_subset (Icc_subset_Icc le_rfl hkn) (fun x hx hx' => by
      rw [hpk x (by simp only [mem_Icc, not_and, not_le] at hx hx'; omega), zero_mul])]
  have h01 : ∀ n, 0 ≤ u n ∧ u n ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hu0]; norm_num
      · rw [hrec n hn]
        constructor
        · exact sum_nonneg (fun l hl => mul_nonneg (hp0 l)
            (ih (n - l) (by simp only [mem_Icc] at hl; omega)).1)
        · calc ∑ l ∈ Icc 1 n, p l * u (n - l) ≤ ∑ l ∈ Icc 1 n, p l :=
                sum_le_sum (fun l hl => mul_le_of_le_one_right (hp0 l)
                  (ih (n - l) (by simp only [mem_Icc] at hl; omega)).2)
            _ ≤ 1 := hsum_le n
  have hne : (Icc 1 k).Nonempty := ⟨1, by simp only [mem_Icc]; omega⟩
  refine ⟨fun n _ => h01 n, ?_, ?_, ?_, ?_⟩
  · -- the maximum
    obtain ⟨l0, hl0, hmax⟩ := exists_max_image (Icc 1 k) u hne
    refine ⟨l0, hl0, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases le_or_gt n k with h | h
      · exact hmax n (by simp only [mem_Icc]; omega)
      · calc u n = ∑ l ∈ Icc 1 k, p l * u (n - l) := hrec' n h.le
          _ ≤ ∑ l ∈ Icc 1 k, p l * u l0 := sum_le_sum (fun l hl => mul_le_mul_of_nonneg_left
              (ih (n - l) (by simp only [mem_Icc] at hl; omega)
                (by simp only [mem_Icc] at hl; omega)) (hp0 l))
          _ = u l0 := by rw [← sum_mul, hp1, one_mul]
  · -- the minimum
    intro hk2
    have hne' : (Icc 1 (k - 1)).Nonempty := ⟨1, by simp only [mem_Icc]; omega⟩
    obtain ⟨l1, hl1, hmin⟩ := exists_min_image (Icc 1 (k - 1)) u hne'
    refine ⟨l1, hl1, ?_⟩
    have hm1 : u l1 ≤ 1 := (h01 l1).2
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases lt_or_ge n k with h | h
      · exact hmin n (by simp only [mem_Icc]; omega)
      · calc u l1 = ∑ l ∈ Icc 1 k, p l * u l1 := by rw [← sum_mul, hp1, one_mul]
          _ ≤ ∑ l ∈ Icc 1 k, p l * u (n - l) := sum_le_sum (fun l hl => by
              refine mul_le_mul_of_nonneg_left ?_ (hp0 l)
              simp only [mem_Icc] at hl
              rcases Nat.eq_zero_or_pos (n - l) with h0 | hpos
              · rw [h0, hu0]; exact hm1
              · exact ih (n - l) (by omega) hpos)
          _ = u n := (hrec' n h).symm
  · -- the value 1
    constructor
    · rintro ⟨n, hn1, hun⟩
      have hex : ∃ n, 1 ≤ n ∧ u n = 1 := ⟨n, hn1, hun⟩
      classical
      set n0 := Nat.find hex with hn0def
      obtain ⟨h1n0, hun0⟩ := Nat.find_spec hex
      have hlt1 : ∀ m, 1 ≤ m → m < n0 → u m < 1 := by
        intro m hm1 hm
        have hnot := Nat.find_min hex hm
        have := (h01 m).2
        rcases lt_or_eq_of_le this with h | h
        · exact h
        · exact absurd ⟨hm1, h⟩ hnot
      have hterm : ∑ l ∈ Icc 1 n0, p l * (1 - u (n0 - l)) = ∑ l ∈ Icc 1 n0, p l - u n0 := by
        rw [hrec n0 h1n0, ← sum_sub_distrib]
        exact sum_congr rfl (fun l _ => by ring)
      have hnn : ∀ l ∈ Icc 1 n0, 0 ≤ p l * (1 - u (n0 - l)) :=
        fun l _ => mul_nonneg (hp0 l) (by linarith [(h01 (n0 - l)).2])
      have hsum0 : ∑ l ∈ Icc 1 n0, p l * (1 - u (n0 - l)) = 0 := by
        apply le_antisymm _ (sum_nonneg hnn)
        rw [hterm, hun0]
        linarith [hsum_le n0]
      have hz := (sum_eq_zero_iff_of_nonneg hnn).mp hsum0
      have hpl : ∀ l ∈ Icc 1 n0, l ≠ n0 → p l = 0 := by
        intro l hl hln
        have h1 := hz l hl
        simp only [mem_Icc] at hl
        have h2 : u (n0 - l) < 1 := hlt1 (n0 - l) (by omega) (by omega)
        rcases mul_eq_zero.mp h1 with h | h
        · exact h
        · linarith
      have hS : ∑ l ∈ Icc 1 n0, p l = 1 := by
        have : ∑ l ∈ Icc 1 n0, p l - u n0 = 0 := by rw [← hterm]; exact hsum0
        rw [hun0] at this
        linarith
      have hpn0 : p n0 = 1 := by
        rw [sum_eq_single n0 hpl (fun h => absurd (by simp only [mem_Icc]; omega) h)] at hS
        exact hS
      refine ⟨n0, ?_, hpn0⟩
      simp only [mem_Icc]
      refine ⟨h1n0, ?_⟩
      by_contra hcon
      push_neg at hcon
      rw [hpk n0 hcon] at hpn0
      norm_num at hpn0
    · rintro ⟨j, hj, hpj⟩
      simp only [mem_Icc] at hj
      have hother : ∀ l ∈ Icc 1 k, l ≠ j → p l = 0 := by
        have hsplit := add_sum_erase (Icc 1 k) p (by simp only [mem_Icc]; omega : j ∈ Icc 1 k)
        rw [hp1, hpj] at hsplit
        have hz : ∑ l ∈ (Icc 1 k).erase j, p l = 0 := by linarith
        intro l hl hlj
        exact (sum_eq_zero_iff_of_nonneg (fun x _ => hp0 x)).mp hz l (mem_erase.mpr ⟨hlj, hl⟩)
      refine ⟨j, hj.1, ?_⟩
      rw [hrec j hj.1, sum_eq_single j (fun l hl hlj => by
          rw [hother l (by simp only [mem_Icc] at hl ⊢; omega) hlj, zero_mul])
        (fun h => absurd (by simp only [mem_Icc]; omega) h), hpj, Nat.sub_self, hu0, one_mul]
  · -- the value 0
    constructor
    · rintro ⟨n, hn1, hun⟩
      have hex : ∃ n, 1 ≤ n ∧ u n = 0 := ⟨n, hn1, hun⟩
      classical
      set n0 := Nat.find hex with hn0def
      obtain ⟨h1n0, hun0⟩ := Nat.find_spec hex
      have hnn : ∀ l ∈ Icc 1 n0, 0 ≤ p l * u (n0 - l) :=
        fun l _ => mul_nonneg (hp0 l) (h01 _).1
      have hz := (sum_eq_zero_iff_of_nonneg hnn).mp (by rw [← hrec n0 h1n0]; exact hun0)
      have h1 := hz 1 (by simp only [mem_Icc]; omega)
      have hpos : 0 < u (n0 - 1) := by
        rcases Nat.eq_zero_or_pos (n0 - 1) with h0 | hp
        · rw [h0, hu0]; norm_num
        · have hnot := Nat.find_min hex (show n0 - 1 < n0 by omega)
          rcases lt_or_eq_of_le (h01 (n0 - 1)).1 with h | h
          · exact h
          · exact absurd ⟨hp, h.symm⟩ hnot
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · linarith
    · intro h
      refine ⟨1, le_rfl, ?_⟩
      rw [hrec 1 le_rfl]
      simp [h]

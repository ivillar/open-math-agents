import OMAStatements.S_oeis_a352269

-- Problem: oeis-a352269, Conjecture 1: the row sums of the triangle are A341309.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- a + (a+1) + ... + (a+2j) = (2j+1)(a+j), so n has a partition into 2j+1 consecutive positive
-- parts iff 2j+1 divides n and (j+1)(2j+1) <= n. With s = isqrt(8n+1), (j+1)(2j+1) <= n iff
-- (4j+3)^2 <= 8n+1 iff 4j+3 <= s, which is both 2j+1 <= A003056(n) and (implied by) j+1 <=
-- A351846(n). So k -> 2k-1 matches the nonzero entries of row n with the odd divisors d of n
-- with d <= A003056(n), and each entry is its d.

namespace A352269Aux

open OMA.S_oeis_a352269

theorem hs (a j : ℕ) : ∑ i ∈ Finset.range (2 * j + 1), (a + i) = (2 * j + 1) * (a + j) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h := Finset.sum_range_id_mul_two (2 * j + 1)
  rw [show 2 * j + 1 - 1 = 2 * j by omega] at h
  have h2 : ∑ i ∈ Finset.range (2 * j + 1), i = (2 * j + 1) * j := by
    have : (∑ i ∈ Finset.range (2 * j + 1), i) * 2 = ((2 * j + 1) * j) * 2 := by rw [h]; ring
    omega
  rw [h2]; ring

theorem key (n j : ℕ) :
    (∃ a ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (2 * j + 1), (a + i) = n) ↔
      ((2 * j + 1) ∣ n ∧ (j + 1) * (2 * j + 1) ≤ n) := by
  constructor
  · rintro ⟨a, ha, hsum⟩
    rw [hs] at hsum
    rw [Finset.mem_Icc] at ha
    refine ⟨⟨a + j, hsum.symm⟩, ?_⟩
    rw [← hsum]
    calc (j + 1) * (2 * j + 1) = (2 * j + 1) * (1 + j) := by ring
      _ ≤ (2 * j + 1) * (a + j) := Nat.mul_le_mul_left _ (by omega)
  · rintro ⟨⟨q, hq⟩, hle⟩
    have hq1 : j + 1 ≤ q := by
      rw [hq, mul_comm] at hle
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    have hqn : q ≤ n := by
      rw [hq]; exact Nat.le_mul_of_pos_left q (by omega)
    refine ⟨q - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hs, Nat.sub_add_cancel (by omega), hq]

theorem Tchar (n j : ℕ) :
    T n (j + 1) = if (2 * j + 1) ∣ n ∧ (j + 1) * (2 * j + 1) ≤ n then 2 * j + 1 else 0 := by
  unfold T
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  exact if_congr (key n j) rfl rfl

theorem sq_iff (n j : ℕ) : (j + 1) * (2 * j + 1) ≤ n ↔ 4 * j + 3 ≤ Nat.sqrt (8 * n + 1) := by
  rw [Nat.le_sqrt]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem main' (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (A351846 n), T n k = A341309 n := by
  unfold A341309
  apply Finset.sum_bij_ne_zero (fun k _ _ => 2 * k - 1)
  · intro k hk hT
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩
    rw [Tchar] at hT
    split_ifs at hT with h
    · obtain ⟨hd, hle⟩ := h
      have hs' := (sq_iff n j).mp hle
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨by rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; exact hd, by omega⟩,
        ⟨j, by omega⟩, ?_⟩
      unfold A003056
      omega
    · exact absurd rfl hT
  · intro k₁ hk₁ _ k₂ hk₂ _ he
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro d hd hd0
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, _⟩, ⟨j, rfl⟩, hdle⟩ := hd
    unfold A003056 at hdle
    have hs' : 4 * j + 3 ≤ Nat.sqrt (8 * n + 1) := by omega
    have hle := (sq_iff n j).mpr hs'
    refine ⟨j + 1, ?_, ?_, by omega⟩
    · rw [Finset.mem_Icc]
      unfold A351846
      omega
    · rw [Tchar, if_pos ⟨hdn, hle⟩]
      omega
  · intro k hk hT
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩
    rw [Tchar] at hT ⊢
    split_ifs at hT ⊢ with h
    · omega
    · exact absurd rfl hT

end A352269Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a352269.main :=
  fun n hn => A352269Aux.main' n hn

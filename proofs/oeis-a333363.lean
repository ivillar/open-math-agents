import OMAStatements.S_oeis_a333363

-- Problem: A333363, Resta's closed form for the terms of the lists L[k].
-- Upstream: formal-conjectures statements/oeis-a333363.lean:0 (declaration OMA.S_oeis_a333363.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `f n` be the claimed value and `P m = [f 1, ..., f m]`. By induction on `k`,
`flatten (blocks k) = P (3 (2^k - 1))`: the next flatten is `F ++ [3, 2, 2k+5] ++ F`, and
`f (M+1) = 3`, `f (M+2) = 2`, `f (M+3) = 2k+5` for `M = 3 (2^k - 1)`, while
`f (3 * 2^k + m) = f m` for `1 ≤ m ≤ M` (same residue mod 3, and `v_2 (2^k + j) = v_2 j` for
`0 < j < 2^k`). Hence `L (k+1) = P (3 * 2^k)`, and its `n`-th term is `f n`. -/

namespace A333363Aux

open OMA.S_oeis_a333363

def f (n : ℕ) : ℕ := if 3 ∣ n then 2 * padicValNat 2 (n / 3) + 5 else 4 - n % 3

def P (m : ℕ) : List ℕ := (List.range m).map (fun i => f (i + 1))

theorem v2_mul_odd (v o : ℕ) (ho : Odd o) : padicValNat 2 (2 ^ v * o) = v := by
  have ho' := Nat.odd_iff.mp ho
  have h0 : o ≠ 0 := by omega
  rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) h0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

theorem v2_add (k j : ℕ) (hj : 0 < j) (hjk : j < 2 ^ k) :
    padicValNat 2 (2 ^ k + j) = padicValNat 2 j := by
  obtain ⟨v, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := j) (by omega)
  have ho' := Nat.odd_iff.mp ho
  have hvk : v < k := by
    have h1 : 2 ^ v ≤ 2 ^ v * o := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 2 ^ v < 2 ^ k := lt_of_le_of_lt h1 hjk
    exact (pow_lt_pow_iff_right₀ (by norm_num)).mp h2
  have hsplit : 2 ^ k + 2 ^ v * o = 2 ^ v * (2 ^ (k - v) + o) := by
    rw [mul_add, ← pow_add, Nat.add_sub_cancel' hvk.le]
  have hodd : Odd (2 ^ (k - v) + o) := by
    have he : Even (2 ^ (k - v)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
    exact he.add_odd ho
  rw [hsplit, v2_mul_odd _ _ hodd, v2_mul_odd _ _ ho]

theorem f_shift (k m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * (2 ^ k - 1)) :
    f (3 * 2 ^ k + m) = f m := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold f
  by_cases h : 3 ∣ m
  · obtain ⟨j, rfl⟩ := h
    rw [if_pos ⟨2 ^ k + j, by ring⟩, if_pos ⟨j, rfl⟩,
      show (3 * 2 ^ k + 3 * j) / 3 = 2 ^ k + j by omega, show 3 * j / 3 = j by omega,
      v2_add k j (by omega) (by omega)]
  · rw [if_neg (by omega), if_neg h]
    omega

theorem P_add (a b : ℕ) : P (a + b) = P a ++ (List.range b).map (fun i => f (a + i + 1)) := by
  unfold P
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem P_three (M : ℕ) : P (M + 3) = P M ++ [f (M + 1), f (M + 2), f (M + 3)] := by
  rw [P_add]
  rfl

theorem f_M1 (k : ℕ) : f (3 * (2 ^ k - 1) + 1) = 3 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold f
  rw [if_neg (by omega)]
  omega

theorem f_M2 (k : ℕ) : f (3 * (2 ^ k - 1) + 2) = 2 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold f
  rw [if_neg (by omega)]
  omega

theorem f_M3 (k : ℕ) : f (3 * (2 ^ k - 1) + 3) = 2 * (k + 1) + 3 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold f
  rw [if_pos (by omega), show (3 * (2 ^ k - 1) + 3) / 3 = 2 ^ k by omega, padicValNat.prime_pow]
  ring

theorem flat_eq : ∀ k : ℕ, (blocks k).flatten = P (3 * (2 ^ k - 1))
  | 0 => rfl
  | k + 1 => by
    have hb : blocks (k + 1) = ((blocks k).flatten ++ [3, 2, 2 * (k + 1) + 3]) :: blocks k := rfl
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hM : 3 * (2 ^ (k + 1) - 1) = (3 * (2 ^ k - 1) + 3) + 3 * (2 ^ k - 1) := by
      rw [pow_succ]
      omega
    have e4 : (List.range (3 * (2 ^ k - 1))).map (fun i => f (3 * (2 ^ k - 1) + 3 + i + 1)) =
        P (3 * (2 ^ k - 1)) := by
      unfold P
      refine List.map_congr_left (fun i hi => ?_)
      rw [List.mem_range] at hi
      rw [show 3 * (2 ^ k - 1) + 3 + i + 1 = 3 * 2 ^ k + (i + 1) by omega]
      exact f_shift k (i + 1) (by omega) (by omega)
    rw [hb, List.flatten_cons, flat_eq k, hM, P_add, P_three, f_M1, f_M2, f_M3, e4]

theorem L_eq (k : ℕ) : L (k + 1) = P (3 * 2 ^ k) := by
  have hL : L (k + 1) = (blocks k).flatten ++ [3, 2, 2 * (k + 1) + 3] := rfl
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [hL, flat_eq, show 3 * 2 ^ k = 3 * (2 ^ k - 1) + 3 by omega, P_three, f_M1, f_M2, f_M3]

theorem solve : ∀ k n : ℕ, 1 ≤ n → n ≤ (L k).length →
    (L k).getD (n - 1) 0 = if 3 ∣ n then 2 * padicValNat 2 (n / 3) + 5 else 4 - n % 3 := by
  intro k n hn1 hn2
  rcases k with _ | k
  · have : L 0 = [] := rfl
    rw [this] at hn2
    simp at hn2
    omega
  · rw [L_eq] at hn2 ⊢
    have hlen : (P (3 * 2 ^ k)).length = 3 * 2 ^ k := by simp [P]
    rw [hlen] at hn2
    have hlt : n - 1 < 3 * 2 ^ k := by omega
    rw [List.getD_eq_getElem?_getD]
    simp only [P, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
    rw [Nat.sub_add_cancel hn1]
    rfl

end A333363Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a333363.main := A333363Aux.solve

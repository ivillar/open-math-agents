import OMAStatements.S_oeis_a270309

-- Problem: A270309: row sums of the triangle are A002492 (even rows) and 2*A100157 (odd rows).
-- Upstream: formal-conjectures statements/oeis-a270309.lean:0 (declaration OMA.S_oeis_a270309.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Each row is a palindrome, so its sum is twice the sum of `t(n,k)^2` over `k = 1..n`. For
`n = 2m` the pairs `(k, k+1) = (2j+1, 2j+2)` give `t = m - j` and `t = j + 1`, so the half sum is
`2 (1^2 + ... + m^2)`. For `n = 2p+1` the pairs give `2p+1-2j` and `2j+2`, and `k = n` gives `1`,
so the half sum is `1^2 + ... + (2p+1)^2`. The closed forms follow by induction. -/

namespace A270309Aux

open OMA.S_oeis_a270309 Finset

theorem half (n : ℕ) : rowSum n = 2 * ∑ x ∈ range n, t n (x + 1) ^ 2 := by
  unfold rowSum
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * n + 1 - 1 = n + n by omega, Finset.sum_range_add]
  have h1 : ∑ x ∈ range n, T n (1 + x) = ∑ x ∈ range n, t n (x + 1) ^ 2 := by
    refine sum_congr rfl (fun x hx => ?_)
    rw [mem_range] at hx
    rw [T, if_pos (by omega), add_comm]
  have hr : ∑ j ∈ range n, t n (n - 1 - j + 1) ^ 2 = ∑ j ∈ range n, t n (j + 1) ^ 2 :=
    sum_range_reflect (fun x => t n (x + 1) ^ 2) n
  have h2 : ∑ x ∈ range n, T n (1 + (n + x)) = ∑ x ∈ range n, t n (x + 1) ^ 2 := by
    rw [← hr]
    refine sum_congr rfl (fun x hx => ?_)
    rw [mem_range] at hx
    rw [T, if_neg (by omega), show 2 * n + 1 - (1 + (n + x)) = n - 1 - x + 1 by omega]
  rw [h1, h2]
  ring

theorem pair (g : ℕ → ℕ) (m : ℕ) :
    ∑ x ∈ range (2 * m), g x = ∑ j ∈ range m, (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

theorem sq_sum (m : ℕ) : 6 * ∑ j ∈ range m, (j + 1) ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

theorem even_part (m : ℕ) :
    ∑ x ∈ range (2 * m), t (2 * m) (x + 1) ^ 2 = 2 * ∑ j ∈ range m, (j + 1) ^ 2 := by
  rw [pair]
  have e : ∀ j ∈ range m, t (2 * m) (2 * j + 1) ^ 2 + t (2 * m) (2 * j + 1 + 1) ^ 2 =
      (m - 1 - j + 1) ^ 2 + (j + 1) ^ 2 := by
    intro j hj
    rw [mem_range] at hj
    have v1 : t (2 * m) (2 * j + 1) = m - 1 - j + 1 := by
      simp only [t]
      split_ifs <;> omega
    have v2 : t (2 * m) (2 * j + 1 + 1) = j + 1 := by
      simp only [t]
      split_ifs <;> omega
    rw [v1, v2]
  have hr : ∑ j ∈ range m, (m - 1 - j + 1) ^ 2 = ∑ j ∈ range m, (j + 1) ^ 2 :=
    sum_range_reflect (fun x => (x + 1) ^ 2) m
  rw [sum_congr rfl e, sum_add_distrib, hr]
  ring

theorem odd_part (p : ℕ) :
    ∑ x ∈ range (2 * p + 1), t (2 * p + 1) (x + 1) ^ 2 =
      ∑ j ∈ range p, ((2 * j + 2) ^ 2 + (2 * j + 3) ^ 2) + 1 := by
  rw [sum_range_succ, pair]
  have e : ∀ j ∈ range p, t (2 * p + 1) (2 * j + 1) ^ 2 + t (2 * p + 1) (2 * j + 1 + 1) ^ 2 =
      (2 * (p - 1 - j) + 3) ^ 2 + (2 * j + 2) ^ 2 := by
    intro j hj
    rw [mem_range] at hj
    have v1 : t (2 * p + 1) (2 * j + 1) = 2 * (p - 1 - j) + 3 := by
      simp only [t]
      split_ifs <;> omega
    have v2 : t (2 * p + 1) (2 * j + 1 + 1) = 2 * j + 2 := by
      simp only [t]
      split_ifs <;> omega
    rw [v1, v2]
  have v3 : t (2 * p + 1) (2 * p + 1) = 1 := by
    simp only [t]
    split_ifs <;> omega
  have hr : ∑ j ∈ range p, (2 * (p - 1 - j) + 3) ^ 2 = ∑ j ∈ range p, (2 * j + 3) ^ 2 :=
    sum_range_reflect (fun x => (2 * x + 3) ^ 2) p
  rw [sum_congr rfl e, sum_add_distrib, hr, v3, sum_add_distrib]
  ring

theorem odd_closed (p : ℕ) :
    3 * (∑ j ∈ range p, ((2 * j + 2) ^ 2 + (2 * j + 3) ^ 2) + 1) = (p + 1) * (2 * p + 1) * (4 * p + 3) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ]
    have hsplit : 3 * (∑ j ∈ range p, ((2 * j + 2) ^ 2 + (2 * j + 3) ^ 2) +
        ((2 * p + 2) ^ 2 + (2 * p + 3) ^ 2) + 1) =
        3 * (∑ j ∈ range p, ((2 * j + 2) ^ 2 + (2 * j + 3) ^ 2) + 1) +
          3 * ((2 * p + 2) ^ 2 + (2 * p + 3) ^ 2) := by ring
    rw [hsplit, ih]
    ring

theorem solve : (∀ m : ℕ, 1 ≤ m → rowSum (2 * m) = A002492 m) ∧
    (∀ m : ℕ, 1 ≤ m → rowSum (2 * m - 1) / 2 = A100157 m) := by
  refine ⟨fun m _ => ?_, fun m hm => ?_⟩
  · rw [half, even_part, A002492]
    have h := sq_sum m
    have h2 : 2 * m * (m + 1) * (2 * m + 1) = 3 * (2 * (2 * ∑ j ∈ range m, (j + 1) ^ 2)) := by
      nlinarith [h]
    rw [h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega, half, odd_part, A100157,
      show 2 * (p + 1) - 1 = 2 * p + 1 by omega, show 4 * (p + 1) - 1 = 4 * p + 3 by omega,
      ← odd_closed p, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3),
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

end A270309Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a270309.main := A270309Aux.solve

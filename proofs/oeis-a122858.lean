import OMAStatements.S_oeis_a122858

-- Problem: A122858, Baruchel's conjecture -3 A122858(n) - A229616(n) + 4 A282031(n) = 0.
-- Upstream: formal-conjectures statements/oeis-a122858.lean:0 (declaration OMA.S_oeis_a122858.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For `n ≥ 1` all three are divisor sums of `d * c(d)`, and the combination is
`12 * Sum_{d | n} d * (2 (-1)^d + w(d mod 6) + c3(d))`, where `w = [0, 1, -3, 4, -3, 1]` and
`c3(d) = -2` if `3 | d`, else `1`. The bracket vanishes for each residue of `d` mod 6. At `n = 0`
the values are `1, 1, 1` and `-3 - 1 + 4 = 0`. -/

namespace A122858Aux

open OMA.S_oeis_a122858

theorem term (d : ℕ) : 2 * ((-1 : ℤ) ^ d * (d : ℤ)) + weight229616 d * (d : ℤ) +
    (if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ) = 0 := by
  have hpar : (-1 : ℤ) ^ d = if d % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd d with h | h
    · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]
    · rw [h.neg_one_pow, if_neg (by rw [Nat.odd_iff] at h; omega)]
  rw [hpar]
  have h2 : d % 2 = d % 6 % 2 := by omega
  have h3 : d % 3 = d % 6 % 3 := by omega
  unfold weight229616
  rw [h2, h3]
  rcases (by omega : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5)
    with h | h | h | h | h | h <;> rw [h] <;> norm_num <;> ring

theorem solve : ∀ n : ℕ, -3 * a n - A229616 n + 4 * A282031 n = 0 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a, A229616, A282031]
  · have hn' : n ≠ 0 := by omega
    rw [a, A229616, A282031, if_neg hn', if_neg hn', if_neg hn']
    have key : ∑ d ∈ n.divisors, (2 * ((-1 : ℤ) ^ d * (d : ℤ)) + weight229616 d * (d : ℤ) +
        (if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ)) = 0 :=
      Finset.sum_eq_zero (fun d _ => term d)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at key
    linear_combination 12 * key

end A122858Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a122858.main := A122858Aux.solve

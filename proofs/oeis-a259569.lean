import OMAStatements.S_oeis_a259569
import Mathlib

-- Problem: A259569, Gomez's conjectured row polynomials x^(n+1) - 2(x+1)^(n+1) + (x+2)^(n+1).
-- Upstream: formal-conjectures statements/oeis-a259569.lean:0 (declaration OMA.S_oeis_a259569.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! By induction on `n`, `T(n,k) = C(n+1,k+2) (2^(k+2) - 2)` for `k < n`: the case `k = n-1` is
the second clause, and for smaller `k` the division in the recurrence is exact because
`(n+2) C(n+1,k+2) = (n-k) C(n+2,k+2)`. The coefficient of `x^j` on the right is
`[j = n+1] - 2 C(n+1,j) + 2^(n+1-j) C(n+1,j)`, which vanishes for `j >= n` and equals
`C(n+1,j) (2^(n+1-j) - 2) = T(n, n-1-j)` for `j < n`. -/

namespace A259569Aux

open Polynomial OMA.S_oeis_a259569

theorem hT : ∀ n k, k < n → T n k = (n + 1).choose (k + 2) * (2 ^ (k + 2) - 2) := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [T]
    rcases Nat.lt_or_ge k n with hkn | hkn
    · rw [if_neg (by omega), if_neg (by omega), if_pos hkn, ih k hkn]
      have h := Nat.choose_mul_succ_eq (n + 1) (k + 2)
      have h3 : n + 1 + 1 - (k + 2) = n - k := by omega
      rw [h3] at h
      generalize 2 ^ (k + 2) - 2 = w
      have h2 : (n + 2) * ((n + 1).choose (k + 2) * w) =
          ((n + 1 + 1).choose (k + 2) * w) * (n - k) := by
        calc (n + 2) * ((n + 1).choose (k + 2) * w)
            = ((n + 1).choose (k + 2) * (n + 1 + 1)) * w := by ring
          _ = ((n + 1 + 1).choose (k + 2) * (n - k)) * w := by rw [h]
          _ = _ := by ring
      rw [h2, Nat.mul_div_cancel _ (by omega)]
    · have hk' : k = n := by omega
      subst hk'
      rw [if_neg (by omega), if_pos rfl, Nat.choose_self, one_mul]

theorem solve : ∀ n : ℕ,
    ∑ k ∈ Finset.range n, C ((T n k : ℕ) : ℤ) * X ^ (n - k - 1) =
      (X : ℤ[X]) ^ (n + 1) - 2 * (X + 1) ^ (n + 1) + (X + 2) ^ (n + 1) := by
  intro n
  have hR : (X : ℤ[X]) ^ (n + 1) - 2 * (X + 1) ^ (n + 1) + (X + 2) ^ (n + 1) =
      X ^ (n + 1) - C 2 * (X + C 1) ^ (n + 1) + (X + C 2) ^ (n + 1) := by simp
  rw [hR]
  ext j
  rw [Polynomial.finsetSum_coeff, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul,
    coeff_X_add_C_pow, coeff_X_add_C_pow, one_pow, one_mul]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases Nat.lt_or_ge j n with hj | hj
  · rw [Finset.sum_eq_single (n - 1 - j)]
    · rw [if_pos (by omega), if_neg (by omega), hT n (n - 1 - j) (by omega),
        show n - 1 - j + 2 = n + 1 - j by omega, Nat.choose_symm (by omega)]
      have h2 : 2 ≤ 2 ^ (n + 1 - j) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1 - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      push_cast [h2]
      ring
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by omega))
  · rw [Finset.sum_eq_zero (fun k hk => by
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)])]
    rcases Nat.lt_or_ge (n + 1) j with hj2 | hj2
    · rw [Nat.choose_eq_zero_of_lt hj2, if_neg (by omega)]
      simp
    · rcases (show j = n ∨ j = n + 1 by omega) with h | h
      · rw [h, if_neg (by omega), show n + 1 - n = 1 by omega, Nat.choose_succ_self_right]
        push_cast
        ring
      · rw [h, if_pos rfl, Nat.sub_self, Nat.choose_self]
        norm_num

end A259569Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a259569.main := A259569Aux.solve

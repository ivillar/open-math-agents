import OMAStatements.S_oeis_a332843
import Mathlib

/-!
Proof of the A332843 claim.

Let `W = 10^L` with `L = Nat.log 10 n`, so `W ≤ n < 10 W`, and let `R = n % W` (the number formed
by the last `L` digits). A positive decimal substring `x` of `n` is one of:
* `n` itself;
* `R` (the suffix of width `L`);
* a shorter suffix, so `10 x < W`;
* a block that skips at least one digit on the right, so `x ≤ n / 10`.
If `a + b + c = n` with positive substrings, none is `n`. If at most one of them is `R`, the sum is
too small: using `n ≥ W + R` and `R < W`, linear arithmetic gives a contradiction in each case.
So at least two of them equal `R`.
-/

namespace OMA.A332843Proof

open OMA.S_oeis_a332843

theorem classify (n x : ℕ) (hx : IsDecimalSubstring n x) :
    x = n ∨ x = n % 10 ^ Nat.log 10 n ∨ 10 * x < 10 ^ Nat.log 10 n ∨ 10 * x ≤ n := by
  obtain ⟨s, w, -, -, rfl⟩ := hx
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [pow_zero, Nat.div_one]
    rcases lt_trichotomy w (Nat.log 10 n) with hlt | heq | hgt
    · right; right; left
      have h1 : n % 10 ^ w < 10 ^ w := Nat.mod_lt _ (by positivity)
      have h2 : 10 ^ (w + 1) ≤ 10 ^ Nat.log 10 n := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at h2
      omega
    · right; left; rw [heq]
    · left
      apply Nat.mod_eq_of_lt
      calc n < 10 ^ (Nat.log 10 n).succ := Nat.lt_pow_succ_log_self (by norm_num) n
        _ ≤ 10 ^ w := Nat.pow_le_pow_right (by norm_num) hgt
  · right; right; right
    have h1 : n / 10 ^ s % 10 ^ w ≤ n / 10 ^ s := Nat.mod_le _ _
    have h3 : n / 10 ^ s * 10 ^ s ≤ n := Nat.div_mul_le_self n (10 ^ s)
    have h4 : 10 ≤ 10 ^ s := by
      calc (10 : ℕ) = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    have h5 : n / 10 ^ s * 10 ≤ n / 10 ^ s * 10 ^ s := Nat.mul_le_mul_left _ h4
    omega

end OMA.A332843Proof

open OMA.A332843Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a332843.main := by
  intro n a b c ha hb hc hA hB hC hsum
  have hn : 0 < n := by omega
  have hW : 10 ^ Nat.log 10 n ≤ n := Nat.pow_log_le_self 10 (by omega)
  have hWpos : 0 < 10 ^ Nat.log 10 n := by positivity
  have hR : n % 10 ^ Nat.log 10 n < 10 ^ Nat.log 10 n := Nat.mod_lt _ hWpos
  have hdiv := Nat.div_add_mod n (10 ^ Nat.log 10 n)
  have hq : 0 < n / 10 ^ Nat.log 10 n := Nat.div_pos hW hWpos
  have hmul : 10 ^ Nat.log 10 n ≤ 10 ^ Nat.log 10 n * (n / 10 ^ Nat.log 10 n) :=
    Nat.le_mul_of_pos_right _ hq
  rcases classify n a hA with h1 | h1 | h1 | h1 <;>
  rcases classify n b hB with h2 | h2 | h2 | h2 <;>
  rcases classify n c hC with h3 | h3 | h3 | h3 <;>
  omega

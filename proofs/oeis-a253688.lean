import OMAStatements.S_oeis_a253688
import Mathlib

/-!
OEIS A253688 (Barker's conjectures). For `m ≥ 8` the increment is `5` or `7` by parity, i.e.
`2 d(m) = 12 - 2 (-1)^m`, so `2 b(n) = 12 n - 25 - (-1)^n` for `n ≥ 7` by induction, and then
`4 a(n) = 53 - (-1)^n - 38 n + 12 n^2` for `n ≥ 6` by induction. The recurrence for `n > 9`
follows from the closed form, and the generating function by comparing coefficients (the first
ten directly, the others by the recurrence). The coefficient lemmas follow the merged proof
proofs/oeis-a299290.lean.
-/

namespace OMA.A253688

open OMA.S_oeis_a253688 PowerSeries

lemma d_ge (m : ℕ) (hm : 8 ≤ m) : 2 * (d m : ℤ) = 12 - 2 * (-1) ^ m := by
  rcases Nat.even_or_odd m with he | ho
  · have h2 : m % 2 = 0 := Nat.even_iff.mp he
    rw [he.neg_one_pow]
    simp [d, h2, show ¬ m < 3 by omega, show ¬ m < 4 by omega, show ¬ m < 5 by omega,
      show ¬ m < 6 by omega, show ¬ m < 7 by omega, show ¬ m < 8 by omega] <;> norm_num
  · have h2 : m % 2 = 1 := Nat.odd_iff.mp ho
    rw [ho.neg_one_pow]
    simp [d, h2, show ¬ m < 3 by omega, show ¬ m < 4 by omega, show ¬ m < 5 by omega,
      show ¬ m < 6 by omega, show ¬ m < 7 by omega, show ¬ m < 8 by omega] <;> norm_num

lemma b_ge (n : ℕ) (hn : 7 ≤ n) : 2 * (b n : ℤ) = 12 * n - 25 - (-1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hb : b (n + 1) = b n + d (n + 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rfl
    have hd := d_ge (n + 1) (by omega)
    rw [hb]
    push_cast
    linear_combination ih + hd

lemma a_ge (n : ℕ) (hn : 6 ≤ n) : 4 * (a n : ℤ) = 53 - (-1) ^ n - 38 * n + 12 * n ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have ha : a (n + 1) = a n + b (n + 1) := rfl
    have hb := b_ge (n + 1) (by omega)
    rw [ha]
    push_cast at hb ⊢
    linear_combination ih + 2 * hb

lemma rec4 (m : ℕ) : (a (m + 10) : ℤ) = 2 * a (m + 9) - 2 * a (m + 7) + a (m + 6) := by
  have h0 := a_ge (m + 10) (by omega)
  have h1 := a_ge (m + 9) (by omega)
  have h3 := a_ge (m + 7) (by omega)
  have h4 := a_ge (m + 6) (by omega)
  push_cast at h0 h1 h3 h4
  have h : 4 * (a (m + 10) : ℤ) = 4 * (2 * a (m + 9) - 2 * a (m + 7) + a (m + 6)) := by
    linear_combination h0 - 2 * h1 + 2 * h3 - h4
  linarith

lemma a0 : a 0 = 0 := rfl
lemma a1 : a 1 = 1 := by decide
lemma a2 : a 2 = 4 := by decide
lemma a3 : a 3 = 10 := by decide
lemma a4 : a 4 = 21 := by decide
lemma a5 : a 5 = 39 := by decide
lemma a6 : a 6 = 64 := by decide
lemma a7 : a 7 = 94 := by decide
lemma a8 : a 8 = 129 := by decide
lemma a9 : a 9 = 171 := by decide

lemma coeff_mk_mul_C_mul_X_pow (f : ℕ → ℤ) (c : ℤ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

lemma coeff_C_mul_X_pow' (c : ℤ) (k n : ℕ) :
    coeff n (C c * X ^ k : PowerSeries ℤ) = if n = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

end OMA.A253688

open OMA.S_oeis_a253688 OMA.A253688 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a253688.main := by
  refine ⟨fun n hn => a_ge n (by omega), ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    rw [show m + 10 - 1 = m + 9 by omega, show m + 10 - 3 = m + 7 by omega,
      show m + 10 - 4 = m + 6 by omega]
    exact rec4 m
  · have hP : ((X - 1) ^ 3 * (X + 1) : PowerSeries ℤ) =
        C (-1) * X ^ 0 + C 2 * X ^ 1 + C (-2) * X ^ 3 + C 1 * X ^ 4 := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    have hQ : (-(X * (2 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 + 2 * X ^ 5 + 4 * X ^ 4 + 3 * X ^ 3 +
        2 * X ^ 2 + 2 * X + 1)) : PowerSeries ℤ) =
        C (-1) * X ^ 1 + C (-2) * X ^ 2 + C (-2) * X ^ 3 + C (-3) * X ^ 4 + C (-4) * X ^ 5 +
          C (-2) * X ^ 6 + C 2 * X ^ 7 + C 2 * X ^ 8 + C (-2) * X ^ 9 := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    rw [hP, hQ]
    ext n
    simp only [mul_add, map_add, coeff_mk_mul_C_mul_X_pow, coeff_C_mul_X_pow']
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have h0 : 0 ≤ m + 10 := by omega
      have h1 : 1 ≤ m + 10 := by omega
      have h3 : 3 ≤ m + 10 := by omega
      have h4 : 4 ≤ m + 10 := by omega
      rw [if_pos h0, if_pos h1, if_pos h3, if_pos h4]
      have n1 : ¬ m + 10 = 1 := by omega
      have n2 : ¬ m + 10 = 2 := by omega
      have n3 : ¬ m + 10 = 3 := by omega
      have n4 : ¬ m + 10 = 4 := by omega
      have n5 : ¬ m + 10 = 5 := by omega
      have n6 : ¬ m + 10 = 6 := by omega
      have n7 : ¬ m + 10 = 7 := by omega
      have n8 : ¬ m + 10 = 8 := by omega
      have n9 : ¬ m + 10 = 9 := by omega
      rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8,
        if_neg n9]
      rw [show m + 10 - 0 = m + 10 by omega, show m + 10 - 1 = m + 9 by omega,
        show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, rec4 m]
      ring

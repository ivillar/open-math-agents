import OMAStatements.S_oeis_a115156
import Mathlib

/-!
OEIS A115156: a(n) exists for every n ≥ 1. Let `o = 2^n - 1`, whose binary weight is `n`.
All prime factors of `o` are at least 2, so `2^Ω(o) ≤ o < 2^n` and `Ω(o) < n`. Then
`m = o * 2^(n - Ω(o))` has the same binary weight `n` (doubling appends a binary 0) and
`Ω(m) = Ω(o) + (n - Ω(o)) = n`.
-/

namespace V26Proof

open OMA.S_oeis_a115156

lemma s2_double (m : ℕ) (hm : 0 < m) : s2 (2 * m) = s2 m := by
  unfold s2
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  rw [h1, h2]
  simp

lemma s2_odd (a : ℕ) : s2 (2 * a + 1) = s2 a + 1 := by
  unfold s2
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * a + 1) % 2 = 1 := by omega
  have h2 : (2 * a + 1) / 2 = a := by omega
  rw [h1, h2]
  simp

lemma s2_two_pow_sub_one (n : ℕ) : s2 (2 ^ n - 1) = n := by
  induction n with
  | zero => simp [s2]
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [pow_succ]; omega
    rw [h2, s2_odd, ih]

lemma s2_mul_two_pow (x j : ℕ) (hx : 0 < x) : s2 (x * 2 ^ j) = s2 x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < x * 2 ^ j := Nat.mul_pos hx (by positivity)
    have h : x * 2 ^ (j + 1) = 2 * (x * 2 ^ j) := by rw [pow_succ]; ring
    rw [h, s2_double _ hpos, ih]

lemma pow_len_le_prod (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) : 2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    rw [mul_comm a]
    exact Nat.mul_le_mul ht ha

end V26Proof

open V26Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a115156.main := by
  intro n hn
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  set o := 2 ^ n - 1 with ho
  have ho0 : o ≠ 0 := by omega
  have hΩ : ArithmeticFunction.cardFactors o < n := by
    rw [ArithmeticFunction.cardFactors_apply]
    have hp := pow_len_le_prod o.primeFactorsList
      (fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le)
    rw [Nat.prod_primeFactorsList ho0] at hp
    by_contra hcon
    have hle : n ≤ o.primeFactorsList.length := le_of_not_gt hcon
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hle
    omega
  refine ⟨o * 2 ^ (n - ArithmeticFunction.cardFactors o), ?_, ?_⟩
  · rw [s2_mul_two_pow o _ (Nat.pos_of_ne_zero ho0), ho, s2_two_pow_sub_one]
  · rw [ArithmeticFunction.cardFactors_mul ho0 (by positivity),
      ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
    omega

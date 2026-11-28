import OMAStatements.S_oeis_a321002

-- Problem: oeis-a321002, the sum of A175046 over [2^n, 2^(n+1)) is a(n).
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Appending a bit c below i > 0 (j = 2i + c) prepends c to the binary digits of i, so
-- A175046(2i + c) = c + 2 A175046(i) when c equals the last bit of i (the run is extended), and
-- 3c + 4 A175046(i) otherwise (a new run of length two). Hence A175046(2i) + A175046(2i+1) =
-- 6 A175046(i) + 3 - 2 (i mod 2). Writing S(n) for the block sum, S(n+1) = 6 S(n) + 3 * 2^n
-- - 2 * #(odd i in the block), the odd count is 1 for n = 0 and 2^(n-1) after, S(0) = 3, and
-- induction gives S(n+1) + 2^n = 20 * 6^n.

namespace A321002Aux

open OMA.S_oeis_a321002

def S (n : ℕ) : ℕ := ∑ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), A175046 i

def Od (n : ℕ) : ℕ := ∑ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), i % 2

theorem reindex (f : ℕ → ℕ) (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico (2 * a) (2 * b), f j = ∑ i ∈ Finset.Ico a b, (f (2 * i) + f (2 * i + 1)) := by
  have hr : ∀ m, ∑ j ∈ Finset.range (2 * m), f j =
      ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      ring
  have h1 := Finset.sum_range_add_sum_Ico f (show 2 * a ≤ 2 * b by omega)
  have h2 := Finset.sum_range_add_sum_Ico (fun i => f (2 * i) + f (2 * i + 1)) hab
  beta_reduce at h2
  rw [hr, hr] at h1
  omega

theorem reindex2 (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 1 + 1)), f j =
      ∑ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), (f (2 * i) + f (2 * i + 1)) := by
  have := reindex f (2 ^ n) (2 ^ (n + 1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [← pow_succ', ← pow_succ'] at this
  exact this

theorem ext_step (i c : ℕ) (hi : 0 < i) (hc : c < 2) :
    A175046 (2 * i + c) = if c = i % 2 then c + 2 * A175046 i else 3 * c + 4 * A175046 i := by
  unfold A175046
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * i + c),
    show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega,
    Nat.digits_def' (by norm_num) hi]
  simp only [extRuns]
  split_ifs <;> simp only [Nat.ofDigits_cons, Nat.cast_id] <;> ring

theorem pair (i : ℕ) (hi : 0 < i) :
    A175046 (2 * i) + A175046 (2 * i + 1) + 2 * (i % 2) = 6 * A175046 i + 3 := by
  have h0 := ext_step i 0 hi (by norm_num)
  have h1 := ext_step i 1 hi (by norm_num)
  rw [Nat.add_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [h] at h0 h1
    simp at h0 h1
    omega
  · rw [h] at h0 h1
    simp at h0 h1
    omega

theorem rec (n : ℕ) : S (n + 1) + 2 * Od n = 6 * S n + 3 * 2 ^ n := by
  unfold S Od
  rw [reindex2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun i hi => pair i (by
    have := (Finset.mem_Ico.mp hi).1
    have : 0 < 2 ^ n := by positivity
    omega))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
    pow_succ]
  omega

theorem odd_count (n : ℕ) : Od (n + 1) = 2 ^ n := by
  unfold Od
  rw [reindex2 (· % 2) n]
  rw [Finset.sum_congr rfl (fun i _ => show (2 * i) % 2 + (2 * i + 1) % 2 = 1 by omega)]
  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, pow_succ]
  omega

theorem S0 : S 0 = 3 := by
  have hd : Nat.digits 2 1 = [1] := by norm_num
  simp [S, A175046, hd, extRuns, Nat.ofDigits]

theorem Od0 : Od 0 = 1 := by
  simp [Od]

theorem claim : ∀ n : ℕ, S (n + 1) + 2 ^ n = 20 * 6 ^ n
  | 0 => by
    have := rec 0
    rw [S0, Od0] at this
    simp at this ⊢
    omega
  | n + 1 => by
    have h := rec (n + 1)
    have ih := claim n
    rw [odd_count] at h
    rw [pow_succ 2 n, pow_succ 6 n] at *
    omega

theorem main' (n : ℕ) : a n = ∑ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), A175046 i := by
  show a n = S n
  rcases n with _ | m
  · rw [S0]; rfl
  · have := claim m
    unfold a
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    omega

end A321002Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a321002.main :=
  fun n => A321002Aux.main' n

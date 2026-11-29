import OMAStatements.S_oeis_a331377
import Mathlib

/-!
OEIS A331377: every area is an integer (Legendre's conjecture is not needed). Each step of the
spiral changes `x + y` by `±1`, so the label `L` sits at a point with `x + y ≡ L - 1 (mod 2)`.
For `n ≥ 2` the three primes are odd, so both edge vectors `v, w` from the middle vertex have
even coordinate sum; then `v₁ ≡ v₂` and `w₁ ≡ w₂ (mod 2)`, the determinant `v₁w₂ - v₂w₁` is even and
half its absolute value is an integer. For `n = 1` the triangle 2, 3, 5 has area 1.
-/

namespace V26A331377

open OMA.S_oeis_a331377

lemma dir_sum (r : ℕ) :
    (direction r).1 + (direction r).2 = 1 ∨ (direction r).1 + (direction r).2 = -1 := by
  unfold direction
  split <;> norm_num

lemma walk_par (s : ℕ) : (2 : ℤ) ∣ (walk s).1 + (walk s).2 + s := by
  induction s with
  | zero => simp [walk]
  | succ s ih =>
    have hw : walk (s + 1) = walk s + direction (runState s).1 := rfl
    rw [hw, Prod.fst_add, Prod.snd_add]
    obtain ⟨k, hk⟩ := ih
    rcases dir_sum (runState s).1 with h | h
    · exact ⟨k + 1, by push_cast; linarith⟩
    · exact ⟨k, by push_cast; linarith⟩

lemma spiral_par (L : ℕ) (hL : Odd L) : (2 : ℤ) ∣ (spiral L).1 + (spiral L).2 := by
  have h := walk_par (L - 1)
  obtain ⟨m, hm⟩ := hL
  have hL1 : ((L - 1 : ℕ) : ℤ) = 2 * m := by omega
  unfold spiral
  rw [hL1] at h
  have h2 : (2 : ℤ) ∣ 2 * (m : ℤ) := dvd_mul_right 2 _
  exact (dvd_add_left h2).mp h

lemma det_even (v w : ℤ × ℤ) (hv : (2 : ℤ) ∣ v.1 + v.2) (hw : (2 : ℤ) ∣ w.1 + w.2) :
    ∃ z : ℤ, triangleArea v w = (z : ℚ) := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨b, hb⟩ := hw
  have hdet : v.1 * w.2 - v.2 * w.1 = 2 * (b * v.1 - a * w.1) := by
    linear_combination v.1 * hb - w.1 * ha
  refine ⟨|b * v.1 - a * w.1|, ?_⟩
  unfold triangleArea
  rw [hdet, abs_mul, abs_two]
  push_cast
  ring

lemma prime_odd (k : ℕ) (hk : 2 ≤ k) : Odd (OMA.S_oeis_a331377.prime k) := by
  unfold OMA.S_oeis_a331377.prime
  have hp : (Nat.nth Nat.Prime (k - 1)).Prime := Nat.prime_nth_prime (k - 1)
  have hgt : 2 < Nat.nth Nat.Prime (k - 1) := by
    have h1 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (k - 1) :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two] at h1
    exact h1
  exact hp.odd_of_ne_two (by omega)

lemma sum_sub (P M : ℤ × ℤ) : (P - M).1 + (P - M).2 = (P.1 + P.2) - (M.1 + M.2) := by
  rw [Prod.fst_sub, Prod.snd_sub]
  ring

end V26A331377

open V26A331377 OMA.S_oeis_a331377 in
theorem OMA.solution : type_of% @OMA.S_oeis_a331377.main := by
  intro _ n hn
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h
    have h1 : OMA.S_oeis_a331377.prime 1 = 2 := by
      simp [OMA.S_oeis_a331377.prime, Nat.nth_prime_zero_eq_two]
    have h2 : OMA.S_oeis_a331377.prime (1 + 1) = 3 := by
      simp [OMA.S_oeis_a331377.prime, Nat.nth_prime_one_eq_three]
    have h3 : OMA.S_oeis_a331377.prime (1 + 2) = 5 := by
      simp [OMA.S_oeis_a331377.prime, Nat.nth_prime_two_eq_five]
    refine ⟨1, ?_⟩
    show triangleArea (spiral (OMA.S_oeis_a331377.prime 1) - spiral (OMA.S_oeis_a331377.prime (1 + 1)))
      (spiral (OMA.S_oeis_a331377.prime (1 + 2)) - spiral (OMA.S_oeis_a331377.prime (1 + 1))) =
        ((1 : ℤ) : ℚ)
    rw [h1, h2, h3]
    rw [show spiral 2 = (1, 0) by decide, show spiral 3 = (1, 1) by decide,
      show spiral 5 = (-1, 1) by decide]
    simp only [triangleArea, Prod.mk_sub_mk]
    norm_num
  · have p1 := spiral_par _ (prime_odd n (by omega))
    have p2 := spiral_par _ (prime_odd (n + 1) (by omega))
    have p3 := spiral_par _ (prime_odd (n + 2) (by omega))
    show ∃ z : ℤ, triangleArea
      (spiral (OMA.S_oeis_a331377.prime n) - spiral (OMA.S_oeis_a331377.prime (n + 1)))
      (spiral (OMA.S_oeis_a331377.prime (n + 2)) - spiral (OMA.S_oeis_a331377.prime (n + 1))) =
        (z : ℚ)
    apply det_even
    · rw [sum_sub]
      exact dvd_sub p1 p2
    · rw [sum_sub]
      exact dvd_sub p3 p2

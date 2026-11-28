import OMAStatements.S_oeis_a235450

-- Problem: oeis-a235450, strong divisibility of a(n) = max{d : (2 + 3√3)^n ≡ 1 (mod d)}.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- An integer d divides an element of ℤ[√3] exactly when it divides both coordinates, so the d with
-- α^n ≡ 1 (mod d) are the divisors of g(n) = gcd of the coordinates of α^n - 1, which is positive
-- (the √3-coordinate of α^n is positive), and a(n) = g(n). In ℤ[√3]/(d), α^n = α^m = 1 forces
-- α^gcd(n,m) = 1 (the order of α divides n and m), and conversely α^gcd(n,m) = 1 gives α^n = 1.
-- So d divides a(n) and a(m) iff d divides a(gcd(n,m)), which is the claim.

namespace A235450Aux

open OMA.S_oeis_a235450

theorem pos_pow (n : ℕ) : 0 < ((⟨2, 3⟩ : Zsqrtd 3) ^ (n + 1)).re ∧ 0 < ((⟨2, 3⟩ : Zsqrtd 3) ^ (n + 1)).im := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    obtain ⟨h1, h2⟩ := ih
    first
      | (constructor <;> nlinarith)
      | (norm_num; constructor <;> nlinarith)

theorem dvd_iff (z : Zsqrtd 3) (d : ℕ) : (d : Zsqrtd 3) ∣ z ↔ (d : ℤ) ∣ z.re ∧ (d : ℤ) ∣ z.im := by
  have e : ((d : ℤ) : Zsqrtd 3) = (d : Zsqrtd 3) := Int.cast_natCast d
  rw [← e, Zsqrtd.intCast_dvd]

theorem key (n : ℕ) (d : ℕ) :
    (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ n - 1 ↔ d ∣ Int.gcd (((⟨2, 3⟩ : Zsqrtd 3) ^ n - 1).re) (((⟨2, 3⟩ : Zsqrtd 3) ^ n - 1).im) := by
  rw [dvd_iff, Int.dvd_gcd_iff]

theorem a_val (n : ℕ) (hn : 0 < n) : a n = Int.gcd (((⟨2, 3⟩ : Zsqrtd 3) ^ n - 1).re) (((⟨2, 3⟩ : Zsqrtd 3) ^ n - 1).im) := by
  have hG0 : 0 < Int.gcd (((⟨2, 3⟩ : Zsqrtd 3) ^ n - 1).re) (((⟨2, 3⟩ : Zsqrtd 3) ^ n - 1).im) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    have h2 := h0.2
    simp only [Zsqrtd.im_sub, Zsqrtd.im_one, sub_zero] at h2
    have := (pos_pow (n - 1)).2
    rw [show n - 1 + 1 = n by omega] at this
    linarith
  unfold a
  have hset : {d : ℕ | (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ n - 1} =
      {d : ℕ | d ∣ Int.gcd (((⟨2, 3⟩ : Zsqrtd 3) ^ n - 1).re) (((⟨2, 3⟩ : Zsqrtd 3) ^ n - 1).im)} := by
    ext d
    exact key n d
  rw [hset]
  apply IsGreatest.csSup_eq
  exact ⟨dvd_refl _, fun d hd => Nat.le_of_dvd hG0 hd⟩

theorem key' (n : ℕ) (hn : 0 < n) (d : ℕ) : (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ n - 1 ↔ d ∣ a n := by
  rw [a_val n hn]
  exact key n d

theorem pow_gcd (n m d : ℕ) (hn : (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ n - 1) (hm : (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ m - 1) :
    (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ (Nat.gcd n m) - 1 := by
  have e : ∀ k, (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ k - 1 ↔
      (Ideal.Quotient.mk (Ideal.span {(d : Zsqrtd 3)}) (⟨2, 3⟩ : Zsqrtd 3)) ^ k = 1 := by
    intro k
    rw [← map_pow, ← map_one (Ideal.Quotient.mk (Ideal.span {(d : Zsqrtd 3)})),
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e] at hn hm ⊢
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn) (orderOf_dvd_of_pow_eq_one hm))

theorem pow_of_dvd {g n d : ℕ} (hg : g ∣ n) (h : (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ g - 1) :
    (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ n - 1 := by
  obtain ⟨k, rfl⟩ := hg
  rw [pow_mul]
  exact h.trans (sub_one_dvd_pow_sub_one _ k)

theorem main' (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : Nat.gcd (a n) (a m) = a (Nat.gcd n m) := by
  have hg : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left m hn
  apply Nat.dvd_antisymm
  · exact (key' _ hg _).mp (pow_gcd n m _ ((key' n hn _).mpr (Nat.gcd_dvd_left _ _))
      ((key' m hm _).mpr (Nat.gcd_dvd_right _ _)))
  · apply Nat.dvd_gcd
    · exact (key' n hn _).mp (pow_of_dvd (Nat.gcd_dvd_left n m) ((key' _ hg _).mpr dvd_rfl))
    · exact (key' m hm _).mp (pow_of_dvd (Nat.gcd_dvd_right n m) ((key' _ hg _).mpr dvd_rfl))

end A235450Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a235450.main :=
  fun n m hn hm => A235450Aux.main' n m hn hm

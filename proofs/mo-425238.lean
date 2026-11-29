import OMAStatements.S_mo_425238
import Mathlib

/-!
Character orthogonality. For `x = h - h'`, `y ↦ e^{2πi Q(x,y)}` is a character of the finite group
(`Q` is additive in the second slot). If `x = 0` every term is `1` and the sum is `|G| = |det Q|`.
If `x ≠ 0` the character is nontrivial at some `y₀`, and shifting the summation variable by `y₀`
gives `S = S · χ(y₀)`, so `S = 0`.
-/

open OMA.S_mo_425238 in
theorem OMA.solution : type_of% @OMA.S_mo_425238.main := by
  intro G _ _ _ Q detQ hQ1 hQ2 hnd hdet h h'
  rw [hdet]
  split_ifs with hh
  · subst hh
    simp only [sub_self]
    have h0 : ∀ y, Q 0 y = 0 := by
      intro y
      have := hQ1 0 0 y
      simp only [add_zero] at this
      linarith
    have hterm : ∀ y : G, pairingExp Q 0 y = 1 := by
      intro y
      simp only [pairingExp, h0, Rat.cast_zero, mul_zero, Complex.exp_zero]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Complex.ofReal_natCast]
    exact inv_mul_cancel₀ hc
  · have hx0 : h - h' ≠ 0 := sub_ne_zero.mpr hh
    obtain ⟨y0, hy0⟩ := hnd (h - h') hx0
    have hmul : ∀ y, pairingExp Q (h - h') (y + y0) =
        pairingExp Q (h - h') y * pairingExp Q (h - h') y0 := by
      intro y
      simp only [pairingExp, hQ2, Rat.cast_add]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hS : ∑ y, pairingExp Q (h - h') y = 0 := by
      have e := (Fintype.sum_equiv (Equiv.addRight y0) (fun y => pairingExp Q (h - h') (y + y0))
        (fun y => pairingExp Q (h - h') y) (fun y => rfl)).symm
      rw [Finset.sum_congr rfl (fun y _ => hmul y), ← Finset.sum_mul] at e
      have hz : (∑ y, pairingExp Q (h - h') y) * (1 - pairingExp Q (h - h') y0) = 0 := by
        rw [mul_sub, mul_one, ← e, sub_self]
      rcases mul_eq_zero.mp hz with hz | hz
      · exact hz
      · exact absurd (sub_eq_zero.mp hz).symm hy0
    rw [hS, mul_zero]

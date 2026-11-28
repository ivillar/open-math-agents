import OMAStatements.S_mo_130208

-- Problem: mo-130208, prefix words force a linear lower bound on the target Hamming dimension.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- The words 0^N and 1^N are at distance N, and 0^N, 10^(N-1) at distance 1. The second pair
-- forces c * d <= 1 + ε with d >= 1 a natural number (because (1 - ε) * 1 <= c * d and ε < 1), so
-- c <= 1 + ε. The first pair gives (1 - ε) N <= c * d' with d' <= n, the length of the target
-- words. Hence (1 - ε) N <= (1 + ε) n. At ε = 1/2 this says n >= N/3, while log grows slower
-- than any linear function, so for N large no n <= C log(N + 1) is possible.

namespace MO130208Aux

open OMA.S_mo_130208

theorem dist_0_last (N : ℕ) : hammingDist (prefixWord N 0) (prefixWord N (Fin.last N)) = N := by
  unfold hammingDist
  rw [Finset.filter_true_of_mem]
  · simp
  · intro k _
    simp [prefixWord, Fin.val_last, k.isLt]

theorem dist_0_1 (N : ℕ) (hN : 0 < N) :
    hammingDist (prefixWord N 0) (prefixWord N ⟨1, by omega⟩) = 1 := by
  unfold hammingDist
  rw [Finset.card_eq_one]
  refine ⟨⟨0, hN⟩, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, prefixWord,
    Fin.val_zero]
  constructor
  · intro h
    by_contra hk
    have hk' : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
    have h1 : ¬ k.val < 1 := by omega
    simp [h1] at h
    exact hk' h
  · rintro rfl
    simp

theorem part1 (N n : ℕ) (hN : 0 < N) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ) (h : PreservesChain N n ε f c) :
    (1 - ε) * (N : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  obtain ⟨hc, hall⟩ := h
  obtain ⟨h01a, h01b⟩ := hall 0 ⟨1, by omega⟩
  rw [dist_0_1 N hN] at h01a h01b
  push_cast at h01a h01b
  set D := hammingDist (f (prefixWord N 0)) (f (prefixWord N ⟨1, by omega⟩)) with hD
  have hD1 : (1 : ℝ) ≤ D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0] at h01a
      push_cast at h01a
      linarith
    · exact_mod_cast h0
  have hcle : c ≤ 1 + ε := by nlinarith
  obtain ⟨h0Na, -⟩ := hall 0 (Fin.last N)
  rw [dist_0_last N] at h0Na
  have hle : (hammingDist (f (prefixWord N 0)) (f (prefixWord N (Fin.last N))) : ℝ) ≤ n := by
    have := hammingDist_le_card_fintype (x := f (prefixWord N 0)) (y := f (prefixWord N (Fin.last N)))
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (1 - ε) * (N : ℝ) ≤ c * (hammingDist (f (prefixWord N 0)) (f (prefixWord N (Fin.last N))) : ℝ) :=
        h0Na
    _ ≤ c * n := mul_le_mul_of_nonneg_left hle hc.le
    _ ≤ (1 + ε) * n := mul_le_mul_of_nonneg_right hcle hn0

theorem part2 (C : ℝ) (hC : 0 < C) : ∃ N : ℕ, 0 < N ∧
    ∀ n : ℕ, (n : ℝ) ≤ C * Real.log ((N : ℝ) + 1) →
      ¬ ∃ (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ), PreservesChain N n (1 / 2) f c := by
  have hb := Real.isLittleO_log_id_atTop.bound (c := 1 / (7 * C)) (by positivity)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hb
  refine ⟨⌈a⌉₊ + 1, by omega, ?_⟩
  rintro n hn ⟨f, c, h⟩
  have hN1 : (1 : ℝ) ≤ ((⌈a⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈a⌉₊]
  have hx : a ≤ ((⌈a⌉₊ + 1 : ℕ) : ℝ) + 1 := by
    have := Nat.le_ceil a
    push_cast
    linarith
  have hlog := ha (((⌈a⌉₊ + 1 : ℕ) : ℝ) + 1) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id,
    abs_of_pos (show (0 : ℝ) < ((⌈a⌉₊ + 1 : ℕ) : ℝ) + 1 by linarith)] at hlog
  have hlog' : Real.log (((⌈a⌉₊ + 1 : ℕ) : ℝ) + 1) ≤
      1 / (7 * C) * (((⌈a⌉₊ + 1 : ℕ) : ℝ) + 1) := (le_abs_self _).trans hlog
  have hp := part1 (⌈a⌉₊ + 1) n (by omega) (1 / 2) (by norm_num) (by norm_num) f c h
  have hCl : C * Real.log (((⌈a⌉₊ + 1 : ℕ) : ℝ) + 1) ≤ (((⌈a⌉₊ + 1 : ℕ) : ℝ) + 1) / 7 := by
    have := mul_le_mul_of_nonneg_left hlog' hC.le
    have e : C * (1 / (7 * C) * (((⌈a⌉₊ + 1 : ℕ) : ℝ) + 1)) = (((⌈a⌉₊ + 1 : ℕ) : ℝ) + 1) / 7 := by
      field_simp
    linarith
  linarith

end MO130208Aux

theorem OMA.solution : type_of% @OMA.S_mo_130208.main :=
  ⟨fun N n hN ε h0 h1 f c h => MO130208Aux.part1 N n hN ε h0 h1 f c h, MO130208Aux.part2⟩

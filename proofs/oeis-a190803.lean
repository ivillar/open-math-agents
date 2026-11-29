import OMAStatements.S_oeis_a190803
import Mathlib

-- Problem: A190803, Kimberling's conjectures relating the (a(m)-i)/2 and (a(m)-k)/3 sequences
-- of the generated sets to other generated sets.
-- Upstream: formal-conjectures statements/oeis-a190803.lean:0 (declaration OMA.S_oeis_a190803.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Each identity is an equality of the underlying sets, by induction on the generation rules:
* `b ↦ 2b - 1` maps `Gen(-1,-1)` onto `Gen(-1,0)` (whose elements are odd);
* `c ↦ 3c + 1` maps `Gen(0,1)` onto `Gen(-1,1) \ {1}` (elements are `1 mod 3`);
* `b ↦ 2b - 1` maps `Gen(-1,0)` onto `Gen(-1,2)`;
* `c ↦ 3c + 2` maps `Gen(1,2)` onto the elements `2 mod 3` of `Gen(1,2)`. -/

namespace OMA.A190803Aux

open OMA.S_oeis_a190803

theorem gen_pos {i k : ℤ} (hi : -1 ≤ i) (hk : -1 ≤ k) {x : ℤ} (h : Gen i k x) : 0 < x := by
  induction h with
  | one => norm_num
  | two _ ih => omega
  | three _ ih => omega

-- (1) Dset (-1) 0 = Gen (-1) (-1)
theorem f1 {b : ℤ} (h : Gen (-1) (-1) b) : Gen (-1) 0 (2 * b + -1) := by
  induction h with
  | one => exact Gen.one
  | @two x _ ih =>
    have := Gen.two ih
    convert this using 1 <;> ring
  | @three x _ ih =>
    have := Gen.three ih
    convert this using 1 <;> ring

theorem g1 {y : ℤ} (h : Gen (-1) 0 y) : ∃ c, y = 2 * c + -1 ∧ Gen (-1) (-1) c := by
  induction h with
  | one => exact ⟨1, by norm_num, Gen.one⟩
  | @two x _ ih =>
    obtain ⟨c, rfl, hc⟩ := ih
    exact ⟨2 * c + -1, rfl, Gen.two hc⟩
  | @three x _ ih =>
    obtain ⟨c, rfl, hc⟩ := ih
    exact ⟨3 * c + -1, by ring, Gen.three hc⟩

theorem set1 : Dset (-1) 0 = fun x : ℕ => Gen (-1) (-1) (x : ℤ) := by
  funext b
  apply propext
  constructor
  · rintro ⟨_, hb⟩
    obtain ⟨c, hc, hgc⟩ := g1 hb
    have : (b : ℤ) = c := by omega
    rw [this]; exact hgc
  · intro hb
    exact ⟨by exact_mod_cast gen_pos (by norm_num) (by norm_num) hb, f1 hb⟩

-- (2) Eset (-1) 1 = Gen 0 1
theorem f2 {c : ℤ} (h : Gen 0 1 c) : Gen (-1) 1 (3 * c + 1) := by
  induction h with
  | one => exact Gen.three Gen.one
  | @two x _ ih =>
    have := Gen.two ih
    convert this using 1 <;> ring
  | @three x _ ih =>
    have := Gen.three ih
    convert this using 1

theorem g2 {y : ℤ} (h : Gen (-1) 1 y) : y = 1 ∨ ∃ c, y = 3 * c + 1 ∧ Gen 0 1 c := by
  induction h with
  | one => exact Or.inl rfl
  | @two x _ ih =>
    rcases ih with rfl | ⟨c, rfl, hc⟩
    · left; norm_num
    · right; exact ⟨2 * c + 0, by ring, Gen.two hc⟩
  | @three x _ ih =>
    rcases ih with rfl | ⟨c, rfl, hc⟩
    · right; exact ⟨1, by norm_num, Gen.one⟩
    · right; exact ⟨3 * c + 1, rfl, Gen.three hc⟩

theorem set2 : Eset (-1) 1 = fun x : ℕ => Gen 0 1 (x : ℤ) := by
  funext c
  apply propext
  constructor
  · rintro ⟨hc0, hc⟩
    rcases g2 hc with h | ⟨d, hd, hgd⟩
    · omega
    · have : (c : ℤ) = d := by omega
      rw [this]; exact hgd
  · intro hc
    exact ⟨by exact_mod_cast gen_pos (by norm_num) (by norm_num) hc, f2 hc⟩

-- (3) Dset (-1) 2 = Gen (-1) 0
theorem f3 {b : ℤ} (h : Gen (-1) 0 b) : Gen (-1) 2 (2 * b + -1) := by
  induction h with
  | one => exact Gen.one
  | @two x _ ih =>
    have := Gen.two ih
    convert this using 1 <;> ring
  | @three x _ ih =>
    have := Gen.three ih
    convert this using 1 <;> ring

theorem g3 {y : ℤ} (h : Gen (-1) 2 y) : ∃ c, y = 2 * c + -1 ∧ Gen (-1) 0 c := by
  induction h with
  | one => exact ⟨1, by norm_num, Gen.one⟩
  | @two x _ ih =>
    obtain ⟨c, rfl, hc⟩ := ih
    exact ⟨2 * c + -1, rfl, Gen.two hc⟩
  | @three x _ ih =>
    obtain ⟨c, rfl, hc⟩ := ih
    exact ⟨3 * c + 0, by ring, Gen.three hc⟩

theorem set3 : Dset (-1) 2 = fun x : ℕ => Gen (-1) 0 (x : ℤ) := by
  funext b
  apply propext
  constructor
  · rintro ⟨_, hb⟩
    obtain ⟨c, hc, hgc⟩ := g3 hb
    have : (b : ℤ) = c := by omega
    rw [this]; exact hgc
  · intro hb
    exact ⟨by exact_mod_cast gen_pos (by norm_num) (by norm_num) hb, f3 hb⟩

-- (4) Eset 1 2 = Gen 1 2
theorem f4 {c : ℤ} (h : Gen 1 2 c) : Gen 1 2 (3 * c + 2) := Gen.three h

theorem g4 {y : ℤ} (h : Gen 1 2 y) : y % 3 = 2 → ∃ c, y = 3 * c + 2 ∧ Gen 1 2 c := by
  induction h with
  | one => intro h; norm_num at h
  | @two x hx ih =>
    intro h3
    obtain ⟨c, rfl, hc⟩ := ih (by omega)
    exact ⟨2 * c + 1, by ring, Gen.two hc⟩
  | @three x hx _ =>
    intro _
    exact ⟨x, rfl, hx⟩

theorem set4 : Eset 1 2 = fun x : ℕ => Gen 1 2 (x : ℤ) := by
  funext c
  apply propext
  constructor
  · rintro ⟨_, hc⟩
    obtain ⟨d, hd, hgd⟩ := g4 hc (by omega)
    have : (c : ℤ) = d := by omega
    rw [this]; exact hgd
  · intro hc
    exact ⟨by exact_mod_cast gen_pos (by norm_num) (by norm_num) hc, f4 hc⟩

theorem solve : ∀ n : ℕ, 1 ≤ n →
    d (-1) 0 n = A (-1) (-1) n ∧
    e (-1) 1 n = A 0 1 n ∧
    d (-1) 2 n = A (-1) 0 n ∧
    e 1 2 n = A 1 2 n := by
  intro n _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold d A; rw [set1]
  · unfold e A; rw [set2]
  · unfold d A; rw [set3]
  · unfold e A; rw [set4]

end OMA.A190803Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a190803.main := OMA.A190803Aux.solve

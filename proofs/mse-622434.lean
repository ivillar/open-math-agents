import OMAStatements.S_mse_622434
import Mathlib

-- Problem: mse-622434, no cube is a perfect cuboid.
-- Credit: @ivillar
--
-- A face diagonal d of the cube with edge a > 0 satisfies d² = 2a², so √2 = d / a would be
-- rational.

theorem OMA.solution : type_of% @OMA.S_mse_622434.main := by
  rintro a ⟨ha, -, -, ⟨d, hd⟩, -, -, -⟩
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hdR : (d : ℝ) ^ 2 = 2 * (a : ℝ) ^ 2 := by
    have : d ^ 2 = 2 * a ^ 2 := by rw [hd]; ring
    exact_mod_cast this
  have h1 : ((d : ℝ) / a) ^ 2 = 2 := by
    rw [div_pow, div_eq_iff (by positivity), hdR]
  have h2 : √2 = (d : ℝ) / a := by
    rw [← h1, Real.sqrt_sq (by positivity)]
  exact irrational_sqrt_two.ne_rat ((d : ℚ) / a) (by rw [h2]; push_cast; ring)

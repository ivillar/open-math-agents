import Mathlib

/-!
# Periodization of the squared Fourier transform of a compactly supported L2 function

Status: solved
Source: https://mathoverflow.net/questions/207547

For any real-valued compactly supported function `φ ∈ L^2(ℝ)`, with Fourier transform
`φ̂(ξ) = ∫ t, φ(t) * exp(-i * ξ * t) dt`, the `2π`-periodized squared modulus
`T(x) = ∑_{n ∈ ℤ} |φ̂(x + 2πn)|^2` is a finite cosine trigonometric polynomial
`a_0 + a_1 cos(x) + ... + a_N cos(Nx)` with real coefficients.
-/

namespace OMA.S_mo_207547

noncomputable def fourierHat (φ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ t : ℝ, (φ t : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))

theorem main :
    ∀ φ : ℝ → ℝ, HasCompactSupport φ → MeasureTheory.MemLp φ 2 MeasureTheory.volume →
      ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ x : ℝ,
        (∑' n : ℤ, ‖fourierHat φ (x + 2 * Real.pi * (n : ℝ))‖ ^ 2) =
          ∑ k : Fin (N + 1), a k * Real.cos ((k : ℕ) * x) := by
  sorry

end OMA.S_mo_207547

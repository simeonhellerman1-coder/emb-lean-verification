import Mathlib

open MeasureTheory Set

namespace WP14.Terminal
noncomputable section

/-! Proposition 3.1, Step C: the constant reduced partition-function
contribution is the scalar ray of ordinary density 2 sqrt 2.
This is the exact Gaussian integral used in the manuscript. -/
theorem tp11_emb02_scalar_constant_gaussian
    (y : ℝ) (hy : 0 < y) :
    2 * Real.sqrt (2 * y) *
      (∫ u in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y) * u ^ 2) ∂volume) = 1 := by
  rw [integral_gaussian_Ioi]
  have hden : 0 < 2 * y := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hr : Real.pi / (2 * Real.pi * y) = (2 * y)⁻¹ := by
    field_simp
    <;> ring
  rw [hr]
  calc
    2 * Real.sqrt (2 * y) * (Real.sqrt ((2 * y)⁻¹) / 2)
        = Real.sqrt (2 * y) * Real.sqrt ((2 * y)⁻¹) := by ring
    _ = Real.sqrt ((2 * y) * ((2 * y)⁻¹)) := by
      rw [Real.sqrt_mul (le_of_lt hden)]
    _ = 1 := by rw [mul_inv_cancel₀ (ne_of_gt hden)]; norm_num

end
end WP14.Terminal

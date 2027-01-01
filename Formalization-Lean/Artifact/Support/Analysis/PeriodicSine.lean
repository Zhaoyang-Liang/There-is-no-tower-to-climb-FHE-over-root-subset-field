import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A period-one sine and its cubic approximation error -/

noncomputable section
namespace RSFBase

open Real

/-- Period-one sine normalized to have derivative one at zero. -/
def scaledSin (x : ℝ) : ℝ := sin (2 * π * x) / (2 * π)

theorem sin_two_pi_add_int (x : ℝ) (h : ℤ) :
    sin (2 * π * (x + h)) = sin (2 * π * x) := by
  rw [mul_add, mul_comm (2 * π) (h : ℝ), Real.sin_add_int_mul_two_pi]

theorem scaledSin_add_int (x : ℝ) (h : ℤ) : scaledSin (x + h) = scaledSin x := by
  rw [scaledSin, scaledSin, sin_two_pi_add_int]

/-- Strict away from zero, without a small-argument assumption. -/
theorem abs_scaledSin_sub_lt {x : ℝ} (hx : x ≠ 0) :
    |scaledSin x - x| < (2 * π) ^ 2 * |x| ^ 3 / 6 := by
  have hpos : 0 < 2 * π := by positivity
  have hlt (y : ℝ) (hy : 0 < y) : |y - sin y| < |y| ^ 3 / 6 := by
    rw [abs_of_pos hy, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hy.le))]
    linarith [Real.sin_gt_sub_cube hy]
  have hb : |2 * π * x - sin (2 * π * x)| < |2 * π * x| ^ 3 / 6 := by
    rcases hx.lt_or_gt with hn | hp
    · have he := hlt (-(2 * π * x)) (neg_pos.mpr (mul_neg_of_pos_of_neg hpos hn))
      rw [Real.sin_neg, neg_sub_neg, abs_neg, abs_sub_comm] at he
      exact he
    · exact hlt _ (mul_pos hpos hp)
  have he : x - scaledSin x = (2 * π * x - sin (2 * π * x)) / (2 * π) := by
    rw [sub_div, mul_div_cancel_left₀ _ hpos.ne', scaledSin]
  rw [abs_sub_comm, he, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  rw [abs_mul, abs_of_pos hpos] at hb
  exact hb.trans_eq (by ring)

/-- The non-strict bound includes zero, where equality holds. -/
theorem abs_scaledSin_sub_le (x : ℝ) :
    |scaledSin x - x| ≤ (2 * π) ^ 2 * |x| ^ 3 / 6 := by
  by_cases hx : x = 0
  · simp [hx, scaledSin]
  · exact (abs_scaledSin_sub_lt hx).le

/-- A normalization by J + 2 places every bounded lifted coefficient inside (-1,1). -/
theorem abs_normalized_lift_lt_one {J x : ℝ} {h : ℤ} (hx : |x| ≤ 1 / 8)
    (hh : |(h : ℝ)| ≤ J) :
    |(x + h) / (J + 2)| ≤ (J + 1 / 8) / (J + 2) ∧ (J + 1 / 8) / (J + 2) < 1 := by
  have hj : 0 < J + 2 := by linarith [abs_nonneg (h : ℝ)]
  rw [abs_div, abs_of_pos hj, div_lt_one hj]
  exact ⟨div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hj.le, by linarith⟩

end RSFBase

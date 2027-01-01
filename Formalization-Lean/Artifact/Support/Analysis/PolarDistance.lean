import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination

/-! # Bounds in polar coordinates -/

namespace RSFBase
open Complex

theorem phase_distance (x y : ℝ) :
    ‖exp (x * I) - exp (y * I)‖ ≤ |x - y| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  rw [Real.norm_eq_abs, ofReal_sub, mul_comm, sub_mul, exp_sub,
    div_sub_one (exp_ne_zero _), norm_div, norm_exp_ofReal_mul_I, div_one] at h
  exact h

theorem polar_distance {r s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    ‖(r : ℂ) * exp (x * I) - (s : ℂ) * exp (y * I)‖ ≤ |r - s| + s * |x - y| := by
  have h := norm_sub_le_norm_sub_add_norm_sub ((r : ℂ) * exp (x * I))
    ((s : ℂ) * exp (x * I)) ((s : ℂ) * exp (y * I))
  rw [← sub_mul, ← mul_sub, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    ← ofReal_sub, norm_real, Real.norm_eq_abs, norm_mul, norm_real,
    Real.norm_of_nonneg hs] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (phase_distance x y) hs))

theorem polar_at_center (z : ℂ) (x : ℝ) :
    z = (‖z‖ : ℂ) * exp (((x + arg (z / exp (x * I)) : ℝ) : ℂ) * I) := by
  have h := norm_mul_exp_arg_mul_I (z / exp (x * I))
  rw [norm_div, norm_exp_ofReal_mul_I, div_one, eq_div_iff (exp_ne_zero _)] at h
  rw [ofReal_add, add_mul, exp_add]
  refine h.symm.trans ?_
  ring

end RSFBase

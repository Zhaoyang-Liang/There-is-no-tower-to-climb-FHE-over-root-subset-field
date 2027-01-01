import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Uniform geometric bound on the complex exponential Taylor remainder -/

namespace RSFBase

/-- On a closed disk of radius R below n+1 the ratio of successive absolute
terms from degree n onward is at most R/(n+1). -/
theorem norm_exp_sub_taylor_le (n : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R)
    (hR : R < (n : ℝ) + 1) :
    ‖Complex.exp z - ∑ i ∈ Finset.range n, z ^ i / (i.factorial : ℂ)‖ ≤
      R ^ n / ((n.factorial : ℝ) * (1 - R / ((n : ℝ) + 1))) := by
  have h₀ := (norm_nonneg z).trans hz
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hq := hasSum_geometric_of_lt_one (div_nonneg h₀ hn.le) ((div_lt_one hn).mpr hR)
  have h := (hasSum_nat_add_iff' n).mpr (NormedSpace.expSeries_div_hasSum_exp z)
  rw [Complex.exp_eq_exp_ℂ, div_mul_eq_div_div, div_eq_mul_inv (R ^ n / (n.factorial : ℝ))]
  refine h.norm_le_of_bounded (hq.mul_left (R ^ n / (n.factorial : ℝ))) ?_
  intro i
  simp only [norm_div, norm_pow, Complex.norm_natCast]
  induction i with
  | zero =>
    rw [zero_add, pow_zero, mul_one]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity)
  | succ i ih =>
    rw [Nat.succ_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm
      (((i+n : ℕ) : ℝ) + 1), pow_succ, mul_div_mul_comm, pow_succ, ← mul_assoc]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    exact div_le_div₀ h₀ hz hn (by simp)

/-- The size of the complex exponential at the reference argument depends
only on its real part, even when the imaginary part is large. -/
theorem norm_exp_sub_exp_le_of_re_le {z w : ℂ} {r : ℝ}
    (hd : ‖z - w‖ ≤ 1) (hw : w.re ≤ r) (hr : 0 ≤ r) (hr' : r < 1) :
    ‖Complex.exp z - Complex.exp w‖ ≤ 2 * ‖z - w‖ * (1 / (1 - r)) := by
  have he : Complex.exp z - Complex.exp w =
      (Complex.exp (z - w) - 1) * Complex.exp w := by
    rw [sub_mul, one_mul, ← Complex.exp_add, sub_add_cancel]
  rw [he, norm_mul, Complex.norm_exp]
  exact mul_le_mul (Complex.norm_exp_sub_one_le hd)
    ((Real.exp_le_exp.mpr hw).trans (Real.exp_bound_div_one_sub_of_interval hr hr'))
    (Real.exp_pos _).le (by positivity)

end RSFBase

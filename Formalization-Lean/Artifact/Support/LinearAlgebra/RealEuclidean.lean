import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-! # Euclidean bounds on finite real coordinate vectors -/

noncomputable section
namespace RSFBase
open WithLp
variable {I : Type*} [Fintype I]

def l2 (x : I → ℝ) : ℝ := ‖(toLp 2 x : EuclideanSpace ℝ I)‖

theorem l2_eq (x : I → ℝ) : l2 x = √(∑ i, |x i| ^ 2) := by
  simp [l2, EuclideanSpace.norm_eq, Real.norm_eq_abs]

theorem l2_nonneg (x : I → ℝ) : 0 ≤ l2 x := norm_nonneg _

theorem l2_add (x y : I → ℝ) : l2 (x + y) ≤ l2 x + l2 y :=
  norm_add_le (toLp 2 x : EuclideanSpace ℝ I) (toLp 2 y)

theorem l2_sub (x y z : I → ℝ) : l2 (x - z) ≤ l2 (x - y) + l2 (y - z) := by
  simpa only [sub_add_sub_cancel] using l2_add (x - y) (y - z)

theorem l2_le {x y : I → ℝ} (h : ∀ i, |x i| ≤ y i) : l2 x ≤ l2 y := by
  rw [l2_eq, l2_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) ((h i).trans (le_abs_self _)) 2)

theorem l2_const (c : ℝ) :
    l2 (fun _ : I => c) = √(Fintype.card I) * |c| := by
  rw [l2_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (abs_nonneg _)]

theorem l2_scale (c : ℝ) (x : I → ℝ) :
    l2 (fun i => c * x i) = |c| * l2 x := by
  rw [l2_eq, l2_eq]
  simp only [abs_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _)]

theorem l2_abs (x : I → ℝ) : l2 (fun i => |x i|) = l2 x := by
  simp only [l2_eq, abs_abs]

theorem l2_cubic_le (x : I → ℝ) :
    l2 (fun i => |x i| ^ 3) ≤ ‖x‖ ^ 2 * l2 x := by
  have h (i) : |(|x i| ^ 3)| ≤ ‖x‖ ^ 2 * |x i| := by
    rw [abs_of_nonneg (by positivity : 0 ≤ |x i| ^ 3), pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) 2) (abs_nonneg _)
  exact (l2_le h).trans_eq (by rw [l2_scale, l2_abs, abs_of_nonneg (sq_nonneg _)])

theorem l2_cubic_add {x y : I → ℝ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ i, |y i| ≤ c * |x i| ^ 3 + d) :
    l2 y ≤ c * ‖x‖ ^ 2 * l2 x + √(Fintype.card I) * d := by
  refine (l2_le h).trans ((l2_add (fun i => c * |x i| ^ 3) (fun _ => d)).trans ?_)
  rw [l2_scale, abs_of_nonneg hc, l2_const, abs_of_nonneg hd, mul_assoc c]
  exact add_le_add (mul_le_mul_of_nonneg_left (l2_cubic_le x) hc) le_rfl

end RSFBase

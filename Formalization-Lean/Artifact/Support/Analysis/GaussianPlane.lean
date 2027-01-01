import Artifact.Support.LinearAlgebra.PlaneForm
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating positive Gaussian kernels on the plane -/

noncomputable section
namespace RSFBase
open MeasureTheory Real
open scoped ENNReal

theorem gaussian_linear_integral {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (exp (-a*x^2 + 2*b*x + c))) =
      ENNReal.ofReal (√(π/a) * exp (c + b^2/a)) := by
  have he (x : ℝ) : exp (-a*x^2 + 2*b*x + c) =
      exp (-a*(x-b/a)^2) * exp (c + b^2/a) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have hi := ((integrable_exp_neg_mul_sq ha).comp_sub_right (b/a)).mul_const (exp (c + b^2/a))
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le),
    integral_mul_const, integral_sub_right_eq_self (fun x => exp (-a*x^2)), integral_gaussian]

namespace PlaneForm
variable (H : PlaneForm)

theorem gaussian_integral (hy : 0 < H.yy) (hd : 0 < H.determinant) (a b : ℝ) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (exp (-H.eval p.1 p.2 + 2*(a*p.1 + b*p.2)))
      ∂(volume.prod volume)) =
      ENNReal.ofReal (π / √H.determinant * exp (H.inverseForm a b)) := by
  let d := H.determinant / H.yy
  let m := a - H.xy * b / H.yy
  let c := b^2/H.yy
  have hp : 0 < d := div_pos hd hy
  have inside (x y : ℝ) : -H.eval x y + 2*(a*x+b*y) =
      -H.yy*y^2 + 2*(b-H.xy*x)*y + (-H.xx*x^2+2*a*x) := by unfold eval; ring
  have outside (x : ℝ) :
      -H.xx*x^2 + 2*a*x + (b-H.xy*x)^2/H.yy = -d*x^2 + 2*m*x + c := by
    unfold d c m determinant
    field_simp
    ring
  have constant : c + m^2/d = H.inverseForm a b := by
    unfold inverseForm d c m
    field_simp
    unfold determinant
    ring
  have normalizer : √(π/H.yy) * √(π/d) = π / √H.determinant := by
    rw [← sqrt_mul (by positivity : 0 ≤ π/H.yy),
      show π/H.yy * (π/d) = π^2/H.determinant by unfold d; field_simp,
      sqrt_div (sq_nonneg _), sqrt_sq pi_pos.le]
  rw [lintegral_prod _ (by unfold eval; fun_prop)]
  simp_rw [inside, gaussian_linear_integral hy, outside,
    ENNReal.ofReal_mul (by positivity : 0 ≤ √(π/H.yy))]
  rw [lintegral_const_mul _ (by fun_prop), gaussian_linear_integral hp,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ √(π/H.yy)), constant, ← mul_assoc, normalizer]

end PlaneForm
end RSFBase

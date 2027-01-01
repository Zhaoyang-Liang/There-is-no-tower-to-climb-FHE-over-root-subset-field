import Artifact.Support.NoiseAnalysis.Moments
import Artifact.Support.LinearAlgebra.RealRowOperator
import Artifact.Support.LinearAlgebra.RealEuclidean

/-! # Complex output rows acting on real linear maps and real residuals -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open Matrix WithLp
variable {I J : Type*} [Fintype I] [Fintype J]

def pullRow (s : I → ℂ) (A : Matrix I J ℝ) (j : J) := ∑ i, s i * (A i j : ℂ)

theorem project_pull (s : I → ℂ) (A : Matrix I J ℝ) (x : J → ℝ) :
    project (pullRow s A) x = project s (A *ᵥ x) := by
  simp only [project, pullRow, Finset.sum_mul, mulVec, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem project_sum (s : I → ℂ) (x y : I → ℝ) :
    project s (x+y) = project s x + project s y := by
  simp [project, mul_add, Finset.sum_add_distrib]

theorem project_coeff_sum (s t : I → ℂ) (x : I → ℝ) :
    project (s+t) x = project s x + project t x := by
  simp [project, add_mul, Finset.sum_add_distrib]

theorem project_scale (b : ℂ) (s : I → ℂ) (x : I → ℝ) :
    project (b • s) x = b * project s x := by
  simp [project, Finset.mul_sum, mul_assoc]

theorem project_real_min (s : I → ℂ) (x H : I → ℝ) (hx : ∀ i, |x i| ≤ H i) :
    ‖project s x‖ ≤ min (∑ i, ‖s i‖ * H i) (‖realRowOperator s‖ * l2 H) := by
  apply le_min
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
  · exact ((realRowOperator s).le_opNorm (toLp 2 x)).trans
      (mul_le_mul_of_nonneg_left (l2_le hx) (norm_nonneg _))

end RSFBase.NoiseAnalysis

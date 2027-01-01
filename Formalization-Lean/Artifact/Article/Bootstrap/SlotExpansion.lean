import Artifact.Article.Bootstrap.LocalRecovery
import Artifact.Support.NoiseAnalysis.RowComposition

/-! # From a coefficient expansion to one complex slot (U27) -/

noncomputable section
namespace RSF
open RSFBase NoiseAnalysis Matrix Real

def residueBudget (C D ur ui br bi E : ℝ) :=
  |C| * ur + |D| * ui + π * exp (2 * π * bi) * (br^2 + bi^2) + E / (2 * π)

theorem real_remainder_bound (C D x ε u v r t fit : ℝ)
    {ur ui br bi E : ℝ} (he : ε = 1 ∨ ε = -1)
    (hr : |r| ≤ ur) (ht : |t| ≤ ui) (hu : |u| ≤ br) (hv : |v| ≤ bi)
    (hf : |fit| ≤ E / (2 * π)) :
    |C*r - D*t + localResidual x ε u v + fit| ≤ residueBudget C D ur ui br bi E := by
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hf)
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  · refine (localResidual_le he x u v).trans ?_
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv
        (by positivity))) pi_pos.le
    · exact add_le_add ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hu 2))
        ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hv 2))

variable {I J : Type*} [Fintype I] [Fintype J]

def jacobian [DecidableEq I] (C D : I → ℝ) (U W : Matrix I J ℝ) :=
  diagonal C * U - diagonal D * W

theorem split_real_row [DecidableEq I] (C D φ R fit op p q r t : I → ℝ)
    (U W : Matrix I J ℝ) (X : J → ℝ) (hp : p = U *ᵥ X + r) (hq : q = W *ᵥ X + t) :
    (fun i => φ i + C i * p i - D i * q i + R i + fit i + op i) =
      φ + jacobian C D U W *ᵥ X +
        (fun i => C i * r i - D i * t i + R i + fit i) + op := by
  rw [jacobian, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hp, hq]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, mulVec_diagonal]
  ring

def slotBias (s : I → ℂ) (x₀ φ : I → ℝ) (a b u : ℂ) :=
  (a*b - 1) * u + b * project s (φ - x₀)

def slotRow (s : I → ℂ) (b : ℂ) (A : Matrix I J ℝ) (L : J → ℂ) :=
  b • pullRow s A + L

theorem slot_expansion (s : I → ℂ) (x₀ φ xhat r op : I → ℝ) (A : Matrix I J ℝ)
    (X : J → ℝ) (L : J → ℂ) (a b u d : ℂ)
    (h₀ : project s x₀ = a * u) (hx : xhat = φ + A *ᵥ X + r + op) :
    b * project s xhat + d - u - (slotBias s x₀ φ a b u + project (slotRow s b A L) X) =
      b * project s op + d - project L X + b * project s r := by
  rw [slotBias, slotRow, hx, project_coeff_sum, project_scale, project_pull, project_sub, h₀]
  simp only [project_sum]
  ring

theorem slot_remainder (s : I → ℂ) (x₀ φ xhat r op H : I → ℝ) (A : Matrix I J ℝ)
    (X : J → ℝ) (L : J → ℂ) (a b u d : ℂ)
    (h₀ : project s x₀ = a * u) (hx : xhat = φ + A *ᵥ X + r + op)
    {Q : ℝ} (hq : ‖b * project s op + d - project L X‖ ≤ Q) (hr : ∀ i, |r i| ≤ H i) :
    ‖b * project s xhat + d - u - (slotBias s x₀ φ a b u + project (slotRow s b A L) X)‖ ≤
      Q + ‖b‖ * min (∑ i, ‖s i‖ * H i) (‖realRowOperator s‖ * l2 H) := by
  rw [slot_expansion _ _ _ _ _ _ _ _ _ _ _ _ _ h₀ hx]
  refine (norm_add_le _ _).trans (add_le_add hq ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (project_real_min _ _ _ hr) (norm_nonneg _)

theorem residual_operation (s : I → ℂ) (op : I → ℝ) (b d : ℂ)
    {E Ed : ℝ} (he : l2 op ≤ E) (hd : ‖d‖ ≤ Ed) :
    ‖b * project s op + d‖ ≤ ‖b‖ * ‖realRowOperator s‖ * E + Ed := by
  refine (norm_add_le _ _).trans (add_le_add ?_ hd)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((real_project_le _ _).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))) (norm_nonneg _)

end RSF

import Artifact.Support.Analysis.SecondOrder
import Artifact.Support.Analysis.PeriodicSine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Input perturbations of a scaled sine with an exponential amplitude -/

noncomputable section
namespace RSFBase
open Real

def dampedSine (x u v t : ℝ) :=
  exp (-(2 * π) * v * t) * sin (2 * π * (x + t * u)) / (2 * π)

def dampedSlope (x u v t : ℝ) :=
  exp (-(2 * π) * v * t) * (u * cos (2 * π * (x + t * u)) - v * sin (2 * π * (x + t * u)))

def dampedCurvature (x u v t : ℝ) :=
  2 * π * exp (-(2 * π) * v * t) * ((v ^ 2 - u ^ 2) * sin (2 * π * (x + t * u)) -
    2 * u * v * cos (2 * π * (x + t * u)))

theorem dampedSine_deriv (x u v t : ℝ) :
    HasDerivAt (dampedSine x u v) (dampedSlope x u v t) t := by
  have ha := ((hasDerivAt_id' t).const_mul (-(2 * π) * v)).exp
  have hb := (((hasDerivAt_id' t).mul_const u).const_add x).const_mul (2 * π)
  convert (ha.mul hb.sin).div_const (2 * π) using 1 <;> try rfl
  unfold dampedSlope
  try simp only [Pi.mul_apply]
  field_simp
  ring

theorem dampedSlope_deriv (x u v t : ℝ) :
    HasDerivAt (dampedSlope x u v) (dampedCurvature x u v t) t := by
  have ha := ((hasDerivAt_id' t).const_mul (-(2 * π) * v)).exp
  have hb := (((hasDerivAt_id' t).mul_const u).const_add x).const_mul (2 * π)
  convert ha.mul ((hb.cos.const_mul u).sub (hb.sin.const_mul v)) using 1 <;> try rfl
  unfold dampedCurvature
  try simp only [Pi.sub_apply]
  ring

theorem damped_initial (x u v : ℝ) :
    HasDerivAt (dampedSine x u v) (u * cos (2 * π * x) - v * sin (2 * π * x)) 0 := by
  simpa [dampedSlope] using dampedSine_deriv x u v 0

private theorem mixed_bound (a b θ : ℝ) :
    |(b ^ 2 - a ^ 2) * sin θ - 2 * a * b * cos θ| ≤ a ^ 2 + b ^ 2 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  have he := sin_sq_add_cos_sq θ
  have hi := congrArg (fun v => v * (a^2 + b^2)^2) he
  nlinarith only [hi, sq_nonneg ((b^2 - a^2) * cos θ + 2 * a * b * sin θ)]

private theorem refined_mixed_bound (x a b t : ℝ) (ht : |t| ≤ 1) :
    |(b^2 - a^2) * sin (2 * π * (x + t * a)) - 2 * a * b * cos (2 * π * (x + t * a))| ≤
      (a ^ 2 + b ^ 2) * (2 * π * (|x| + |a|)) + 2 * |a*b| := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul (2 * a * b)]
  refine add_le_add (mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)) ?_
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg a]⟩
  · refine abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (by positivity)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg a)).trans_eq (one_mul _)
  · rw [mul_assoc (2:ℝ) a b, abs_mul (2:ℝ), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)

def dampedResidual (x u v : ℝ) :=
  dampedSine x u v 1 - scaledSin x - (u * cos (2 * π * x) - v * sin (2 * π * x))

theorem damped_residual_bounds (x u v : ℝ) :
    |dampedResidual x u v| ≤ π * exp (2 * π * |v|) * (u^2 + v^2) ∧
    |dampedResidual x u v| ≤ π * exp (2 * π * |v|) *
      ((u^2 + v^2) * (2 * π * (|x| + |u|)) + 2 * |u*v|) := by
  obtain ⟨t, ht, hh⟩ := segment_remainder _ _ _ (dampedSine_deriv x u v)
    (dampedSlope_deriv x u v)
  have ht' : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.le
  have hex : exp (-(2 * π) * v * t) ≤ exp (2 * π * |v|) := by
    apply exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π)]
    exact (mul_le_mul_of_nonneg_left ht' (by positivity)).trans_eq (mul_one _)
  have h₀ : dampedSine x u v 0 = scaledSin x := by simp [dampedSine, scaledSin]
  have h₁ : dampedSlope x u v 0 = u * cos (2 * π * x) - v * sin (2 * π * x) :=
    by simp [dampedSlope]
  rw [h₀, h₁] at hh
  suffices h : ∀ A : ℝ, |(v^2-u^2) * sin (2 * π * (x+t*u)) -
      2*u*v*cos (2 * π * (x+t*u))| ≤ A →
      |dampedResidual x u v| ≤ π * exp (2 * π * |v|) * A from
    ⟨h _ (mixed_bound u v _), h _ (refined_mixed_bound x u v t ht')⟩
  intro A hA
  rw [dampedResidual, hh, dampedCurvature, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_mul, abs_of_pos (by positivity : 0 < 2 * π * exp (-(2 * π) * v * t))]
  refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hex
    (by positivity : 0 ≤ 2 * π)) hA (abs_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem damped_refined (x u v : ℝ) (h : 0 < u^2 + v^2) :
    |dampedResidual x u v| ≤ π * exp (2 * π * |v|) * (u^2 + v^2) *
      min 1 (2 * π * (|x| + |u|) + 2 * |u*v| / (u^2+v^2)) := by
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  obtain ⟨h₁,h₂⟩ := damped_residual_bounds x u v
  refine le_min h₁ (h₂.trans_eq ?_)
  field_simp

end RSFBase

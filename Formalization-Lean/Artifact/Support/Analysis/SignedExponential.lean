import Artifact.Support.Analysis.PeriodicSine
import Mathlib.Analysis.Complex.Trigonometric

/-! # Signed exponential perturbations and real sine projection -/

namespace RSFBase
open scoped Real

variable {ε ω η J : ℝ} {ζ : ℂ}

/-- Perturbation of a pure imaginary phase. The first-order exponential
tail gives the segment derivative bound simultaneously in all directions. -/
theorem norm_exp_add_sub_of_re_zero {z : ℂ} (hz : z.re = 0) (δ : ℂ) :
    ‖Complex.exp (z + δ) - Complex.exp z‖ ≤ ‖δ‖ * Real.exp ‖δ‖ := by
  have he : Complex.exp (z + δ) - Complex.exp z =
      Complex.exp z * (Complex.exp δ - 1) := by
    rw [Complex.exp_add, mul_sub, mul_one]
  rw [he, norm_mul, Complex.norm_exp, hz, Real.exp_zero, one_mul]
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp δ 1

theorem norm_signed_exp_perturb (hε : ε = 1 ∨ ε = -1) (hω : 0 ≤ ω)
    (hζ : ‖ζ‖ ≤ η) (ξ : ℝ) :
    ‖Complex.exp ((ε : ℂ) * Complex.I * (ω : ℂ) * ((ξ : ℂ) + ζ)) -
      Complex.exp ((ε : ℂ) * Complex.I * (ω : ℂ) * (ξ : ℂ))‖ ≤
      ω * ‖ζ‖ * Real.exp (ω * η) := by
  have hr : ((ε : ℂ) * Complex.I * (ω : ℂ) * (ξ : ℂ)).re = 0 := by simp
  have hn : ‖(ε : ℂ) * Complex.I * (ω : ℂ) * ζ‖ = ω * ‖ζ‖ := by
    have h : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, h,
      abs_of_nonneg hω, one_mul]
  rw [mul_add]
  refine (norm_exp_add_sub_of_re_zero hr _).trans ?_
  rw [hn]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hζ hω)) (mul_nonneg hω (norm_nonneg _))

theorem signed_projection_re (ε : ℝ) (r : ℂ) :
    (-(ε : ℂ) * Complex.I * r).re = ε * r.im := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Real projection costs exactly the reciprocal normalization in the
Lipschitz bound for either sign. -/
theorem abs_signed_projection_sub_le (hε : ε = 1 ∨ ε = -1) (a b : ℂ) :
    |(-(ε : ℂ) * Complex.I * a).re / (2 * π) -
      (-(ε : ℂ) * Complex.I * b).re / (2 * π)| ≤ ‖a - b‖ / (2 * π) := by
  have hs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  rw [signed_projection_re, signed_projection_re, ← sub_div, ← mul_sub, abs_div,
    abs_mul, hs, one_mul, ← Complex.sub_im, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) (by positivity)

theorem signed_projection_exp (hε : ε = 1 ∨ ε = -1) (ω ξ : ℝ) :
    (-(ε : ℂ) * Complex.I *
      (Complex.exp ((ε : ℂ) * Complex.I * (ω : ℂ) * (ξ : ℂ)) - 1)).re =
    Real.sin (ω * ξ) := by
  have he : (ε : ℂ) * Complex.I * (ω : ℂ) * (ξ : ℂ) =
      ((ε * (ω * ξ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [signed_projection_re, Complex.sub_im, he, Complex.exp_ofReal_mul_I_im,
    Complex.one_im, sub_zero]
  rcases hε with rfl | rfl <;> simp

/-- The signed exponential projection drops any integral part of the input. -/
theorem signed_projection_lift (hε : ε = 1 ∨ ε = -1) (hJ : 0 ≤ J) (x : ℝ) (h : ℤ) :
    let ξ := (x + h) / (J + 2)
    let ω := 2 * π * (J + 2)
    (-(ε : ℂ) * Complex.I *
      (Complex.exp ((ε : ℂ) * Complex.I * (ω : ℂ) * (ξ : ℂ)) - 1)).re / (2 * π) =
      scaledSin x := by
  intro ξ ω
  have hj : J + 2 ≠ 0 := by positivity
  rw [signed_projection_exp hε]
  dsimp only [ω, ξ, scaledSin]
  rw [mul_assoc, mul_div_cancel₀ _ hj, sin_two_pi_add_int]

end RSFBase

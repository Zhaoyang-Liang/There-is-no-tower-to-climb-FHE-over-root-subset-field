import Artifact.Article.Bootstrap.FullRecovery
import Artifact.Support.Analysis.DampedSine

/-! # Separate perturbations of the real and imaginary inputs (L53) -/

noncomputable section
namespace RSF
open RSFBase Real

def realPerturb (J x₀ x : ℝ) (ζ : ℂ) := x - x₀ + (J+2) * ζ.re
def imagPerturb (J : ℝ) (ζ : ℂ) := (J+2) * ζ.im

def idealPerturbed (x ε u v : ℝ) := dampedSine x u (ε * v) 1

/-- Evaluate the perturbed exponential exactly before applying a fit bound. -/
theorem perturbed_projection {J ε : ℝ} (hJ : 0 ≤ J) (he : ε = 1 ∨ ε = -1)
    (x₀ x : ℝ) (h : ℤ) (ζ : ℂ) :
    let t := (((x + h) / (J + 2) : ℝ) : ℂ) + ζ
    let z := (ε : ℂ) * Complex.I * ((2 * π * (J + 2) : ℝ) : ℂ) * t
    recover ε (Complex.exp z - 1) =
      idealPerturbed x₀ ε (realPerturb J x₀ x ζ) (imagPerturb J ζ) := by
  intro t z
  have hr : z.re = -(2 * π) * (ε * imagPerturb J ζ) := by
    simp only [z, t, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, imagPerturb]
    ring
  have hi : z.im = ε * (2 * π * (x₀ + realPerturb J x₀ x ζ + h)) := by
    have h₂ : J + 2 ≠ 0 := by positivity
    simp only [z, t, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, realPerturb]
    field_simp
    ring
  rw [recover, signed_projection_re, Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_im,
    hr, hi, idealPerturbed, dampedSine, one_mul, mul_one]
  rcases he with rfl | rfl <;> simp [sin_two_pi_add_int]

def fitError (F : ℂ → ℂ) (J x₀ x ε : ℝ) (h : ℤ) (ζ : ℂ) :=
  recover ε (evalOutput F J x ε h ζ) -
    idealPerturbed x₀ ε (realPerturb J x₀ x ζ) (imagPerturb J ζ)

theorem fitError_le {J x η ηmax ε E : ℝ} {h : ℤ} {ζ : ℂ} {F : ℂ → ℂ} (x₀ : ℝ)
    (hx : |x| ≤ 1 / 8) (hh : |(h : ℝ)| ≤ J)
    (hζ : ‖ζ‖ ≤ η) (hη : η ≤ ηmax) (he : ε = 1 ∨ ε = -1)
    (hF : EvalRectangleBound F J ε E ηmax) :
    |fitError F J x₀ x ε h ζ| ≤ E / (2 * π) := by
  let t := (((x + h) / (J+2) : ℝ) : ℂ) + ζ
  let z := (ε : ℂ) * Complex.I * ((2 * π * (J + 2) : ℝ) : ℂ) * t
  have hp : recover ε (Complex.exp z - 1) =
      idealPerturbed x₀ ε (realPerturb J x₀ x ζ) (imagPerturb J ζ) :=
    perturbed_projection ((abs_nonneg _).trans hh) he x₀ x h ζ
  rw [fitError, ← hp]
  refine (recover_sub_le he _ _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [evalOutput, sub_sub_sub_cancel_right]
  obtain ⟨hr,hi⟩ := evalRecovery_rectangle hx hh hζ hη
  exact hF t hr hi

def localResidual (x ε u v : ℝ) := dampedResidual x u (ε * v)

theorem localResidual_le {ε : ℝ} (he : ε = 1 ∨ ε = -1) (x u v : ℝ) :
    |localResidual x ε u v| ≤ π * exp (2 * π * |v|) * (u^2 + v^2) := by
  have h := (damped_residual_bounds x u (ε * v)).1
  rcases he with rfl | rfl <;> simpa [localResidual] using h

theorem localResidual_refined {ε : ℝ} (he : ε = 1 ∨ ε = -1) (x u v : ℝ)
    (hp : 0 < u^2 + v^2) :
    |localResidual x ε u v| ≤ π * exp (2 * π * |v|) * (u^2 + v^2) *
      min 1 (2 * π * (|x| + |u|) + 2 * |u*v| / (u^2+v^2)) := by
  have hp' : 0 < u^2 + (ε*v)^2 := by rcases he with rfl | rfl <;> simpa using hp
  have h := damped_refined x u (ε * v) hp'
  rcases he with rfl | rfl <;> simpa [localResidual] using h

theorem linearized_recovery (F : ℂ → ℂ) (J x₀ x ε : ℝ) (h : ℤ) (ζ : ℂ) (xhat : ℝ) :
    let u := realPerturb J x₀ x ζ
    let v := imagPerturb J ζ
    let eop := xhat - recover ε (evalOutput F J x ε h ζ)
    xhat = scaledSin x₀ + cos (2 * π * x₀) * u - ε * sin (2 * π * x₀) * v +
      localResidual x₀ ε u v + fitError F J x₀ x ε h ζ + eop := by
  simp only [localResidual, dampedResidual, fitError, idealPerturbed]
  ring

end RSF

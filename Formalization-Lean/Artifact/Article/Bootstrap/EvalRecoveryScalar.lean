import Artifact.Support.Analysis.SignedExponential
import Artifact.Article.Certificates.ScalarApproximation

/-! # Deterministic recovery of one lifted real coefficient -/

namespace RSF
open RSFBase
open scoped Real

variable {J x η ηmax ε E : ℝ} {h : ℤ} {ζ : ℂ} {F : ℂ → ℂ}

/-- The hypothesis required of a scalar evaluator on a single signed branch.
The margin is free. The default is the certified margin of the four schedules. -/
def EvalRectangleBound (F : ℂ → ℂ) (J ε E : ℝ) (ηmax : ℝ := 1 / 2 ^ 24) : Prop :=
  ∀ t : ℂ, |t.re| ≤ (J + 1 / 8) / (J + 2) + ηmax → |t.im| ≤ ηmax →
    ‖F ((ε : ℂ) * Complex.I * t) ^ 64 -
      Complex.exp ((ε : ℂ) * Complex.I * ((2 * π * (J + 2) : ℝ) : ℂ) * t)‖ ≤ E

/-- The full complex perturbation disk of the lifted coefficient lies in
the rectangle on which the scalar approximation was certified. -/
theorem evalRecovery_rectangle (hx : |x| ≤ 1 / 8) (hh : |(h : ℝ)| ≤ J)
    (hζ : ‖ζ‖ ≤ η) (hη : η ≤ ηmax) :
    let t := (((x + h) / (J + 2) : ℝ) : ℂ) + ζ
    |t.re| ≤ (J + 1 / 8) / (J + 2) + ηmax ∧ |t.im| ≤ ηmax := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
  exact ⟨(abs_add_le _ _).trans (add_le_add (abs_normalized_lift_lt_one hx hh).1
    ((Complex.abs_re_le_norm ζ).trans (hζ.trans hη))),
    (Complex.abs_im_le_norm ζ).trans (hζ.trans hη)⟩

/-- Exact evaluation at an unperturbed point recovers the period-one sine,
including for a negative lift and either sign of the packed input. -/
theorem evalRecovery_scalar_ideal (hJ : 0 ≤ J) (hε : ε = 1 ∨ ε = -1) (x : ℝ) (h : ℤ) :
    let ξ := (x + h) / (J + 2)
    let y := (ε : ℂ) * Complex.I * (ξ : ℂ)
    let ω₀ := 2 * π * (J + 2)
    F y = Complex.exp (((ω₀ / 64 : ℝ) : ℂ) * y) →
    (-(ε : ℂ) * Complex.I * (F y ^ 64 - 1)).re / (2 * π) = scaledSin x := by
  intro ξ y ω₀ hF
  have he := Complex.exp_nat_mul (((ω₀ / 64 : ℝ) : ℂ) * y) 64
  rw [Nat.cast_ofNat] at he
  rw [hF, ← he]
  unfold y
  rw [evalPower_phase]
  exact signed_projection_lift hε hJ x h

/-- Keep the individual displacement in the error bound prior to the
cubic approximation of sine. -/
theorem evalRecovery_scalar_projection (hx : |x| ≤ 1 / 8) (hh : |(h : ℝ)| ≤ J)
    (hζ : ‖ζ‖ ≤ η) (hη : η ≤ ηmax) (hε : ε = 1 ∨ ε = -1)
    (hF : EvalRectangleBound F J ε E ηmax) :
    let ξ := (x + h) / (J + 2)
    let t := (ξ : ℂ) + ζ
    let ω₀ := 2 * π * (J + 2)
    let r := F ((ε : ℂ) * Complex.I * t) ^ 64 - 1
    |(-(ε : ℂ) * Complex.I * r).re / (2 * π) - scaledSin x| ≤
      (E + ω₀ * ‖ζ‖ * Real.exp (ω₀ * η)) / (2 * π) := by
  intro ξ t ω₀ r
  have hJ := (abs_nonneg _).trans hh
  have hω : 0 ≤ ω₀ := by unfold ω₀; positivity
  let g := fun u : ℂ => Complex.exp ((ε : ℂ) * Complex.I * (ω₀ : ℂ) * u)
  let a := F ((ε : ℂ) * Complex.I * t) ^ 64
  obtain ⟨hre, him⟩ := evalRecovery_rectangle hx hh hζ hη
  have he : ‖a - g ξ‖ ≤ E + ω₀ * ‖ζ‖ * Real.exp (ω₀ * η) :=
    (norm_sub_le_norm_sub_add_norm_sub a (g t) (g ξ)).trans
      (add_le_add (hF t hre him) (norm_signed_exp_perturb hε hω hζ ξ))
  have hi : (-(ε : ℂ) * Complex.I * (g ξ - 1)).re / (2 * π) = scaledSin x :=
    signed_projection_lift hε hJ x h
  rw [← hi]
  refine (abs_signed_projection_sub_le hε r (g ξ - 1)).trans ?_
  change ‖(a - 1) - (g ξ - 1)‖ / (2 * π) ≤ _
  rw [sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_right he (by positivity)

/-- Pointwise version retaining the magnitude of the actual perturbation. -/
theorem evalRecovery_scalar_pointwise (hx : |x| ≤ 1 / 8) (hh : |(h : ℝ)| ≤ J)
    (hζ : ‖ζ‖ ≤ η) (hη : η ≤ ηmax) (hε : ε = 1 ∨ ε = -1)
    (hF : EvalRectangleBound F J ε E ηmax) :
    let t := (((x + h) / (J + 2) : ℝ) : ℂ) + ζ
    let ω₀ := 2 * π * (J + 2)
    let r := F ((ε : ℂ) * Complex.I * t) ^ 64 - 1
    |(-(ε : ℂ) * Complex.I * r).re / (2 * π) - x| ≤
      (2 * π) ^ 2 / 6 * |x| ^ 3 + (E + ω₀ * ‖ζ‖ * Real.exp (ω₀ * η)) / (2 * π) := by
  intro t ω₀ r
  refine (abs_sub_le _ (scaledSin x) x).trans ?_
  rw [add_comm, div_mul_eq_mul_div]
  exact add_le_add (abs_scaledSin_sub_le x)
    (evalRecovery_scalar_projection hx hh hζ hη hε hF)

/-- Uniform scalar recovery error for every function meeting the rectangle
bound, including all public evaluator schedules. -/
theorem evalRecovery_scalar (hx : |x| ≤ 1 / 8) (hh : |(h : ℝ)| ≤ J)
    (hζ : ‖ζ‖ ≤ η) (hη : η ≤ ηmax) (hε : ε = 1 ∨ ε = -1)
    (hF : EvalRectangleBound F J ε E ηmax) :
    let t := (((x + h) / (J + 2) : ℝ) : ℂ) + ζ
    let ω₀ := 2 * π * (J + 2)
    let r := F ((ε : ℂ) * Complex.I * t) ^ 64 - 1
    |(-(ε : ℂ) * Complex.I * r).re / (2 * π) - x| ≤
      (2 * π) ^ 2 / 6 * |x| ^ 3 + (E + ω₀ * η * Real.exp (ω₀ * η)) / (2 * π) := by
  intro t ω₀ r
  have hJ := (abs_nonneg _).trans hh
  have hω : 0 ≤ ω₀ := by unfold ω₀; positivity
  refine (evalRecovery_scalar_pointwise hx hh hζ hη hε hF).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ hω)
      (Real.exp_pos _).le)) (by positivity))

variable {a : EvalScale.Input} {N : ℕ} {E₀ : ℝ}

theorem ScalarApproximation.rectangleBound (ha : ScalarApproximation a N E₀ E)
    (hε : ε = 1 ∨ ε = -1) : EvalRectangleBound a.value N ε E :=
  fun t hre him => (ha t ε hε hre him).2

theorem ScalarApproximation.evalRecovery (ha : ScalarApproximation a N E₀ E)
    (hx : |x| ≤ 1 / 8) (hh : |(h : ℝ)| ≤ N) (hζ : ‖ζ‖ ≤ η) (hη : η ≤ 1 / 2 ^ 24)
    (hε : ε = 1 ∨ ε = -1) :
    let t := (((x + h) / ((N : ℝ) + 2) : ℝ) : ℂ) + ζ
    let ω₀ := 2 * π * ((N : ℝ) + 2)
    let r := a.value ((ε : ℂ) * Complex.I * t) ^ 64 - 1
    |(-(ε : ℂ) * Complex.I * r).re / (2 * π) - x| ≤
      (2 * π) ^ 2 / 6 * |x| ^ 3 + (E + ω₀ * η * Real.exp (ω₀ * η)) / (2 * π) :=
  evalRecovery_scalar hx hh hζ hη hε (ha.rectangleBound hε)

end RSF

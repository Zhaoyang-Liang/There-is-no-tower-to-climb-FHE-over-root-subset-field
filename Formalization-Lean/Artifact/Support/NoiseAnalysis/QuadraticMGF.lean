import Artifact.Support.Analysis.GaussianPlane
import Artifact.Support.NoiseAnalysis.PlaneProxy

/-! # Exponential moment of a biased planar norm via positive Gaussian kernels -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open ProbabilityTheory MeasureTheory Real
open scoped ENNReal

private def tilt (t : ℝ) (z : ℂ) (p : ℝ × ℝ) :=
  ENNReal.ofReal (exp (-(p.1^2 + p.2^2) + 2*(√t*z.re*p.1 + √t*z.im*p.2)))

private theorem tilt_integral {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    (∫⁻ p, tilt t z p ∂(volume.prod volume)) = ENNReal.ofReal (π * exp (t * ‖z‖ ^ 2)) := by
  let D : PlaneForm := ⟨1,0,1⟩
  have h := D.gaussian_integral zero_lt_one (by norm_num [D, PlaneForm.determinant])
    (√t*z.re) (√t*z.im)
  have he : D.inverseForm (√t*z.re) (√t*z.im) = t * ‖z‖ ^ 2 := by
    simp only [D, PlaneForm.inverseForm, PlaneForm.determinant, mul_pow, sq_sqrt ht,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [he] at h
  simpa [D, PlaneForm.eval, PlaneForm.determinant, tilt] using h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℂ} {H : PlaneForm}

def PlanarMGF (μ : Measure Ω) (Z : Ω → ℂ) (H : PlaneForm) : Prop :=
  ∀ x y, HasSubgaussianMGF (fun ω => x * (Z ω).re + y * (Z ω).im)
    (H.eval x y).toNNReal μ

private theorem tilt_average (h : PlanarMGF μ Z H) (hn : ∀ x y, 0 ≤ H.eval x y)
    (b : ℂ) {t : ℝ} (ht : 0 ≤ t) (p : ℝ × ℝ) :
    (∫⁻ ω, tilt t (b + Z ω) p ∂μ) ≤ ENNReal.ofReal
      (exp (-(H.shifted t).eval p.1 p.2 + 2*(√t*b.re*p.1 + √t*b.im*p.2))) := by
  let u := -(p.1^2+p.2^2) + 2*(√t*b.re*p.1 + √t*b.im*p.2)
  let f := fun ω => p.1 * (Z ω).re + p.2 * (Z ω).im
  have he (ω) : tilt t (b + Z ω) p =
      ENNReal.ofReal (exp u) * ENNReal.ofReal (exp (2 * √t * f ω)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    simp only [tilt, Complex.add_re, Complex.add_im, u, f]
    congr 2
    ring
  have hm := h p.1 p.2
  have hi : Integrable (fun ω => exp (2 * √t * f ω)) μ := hm.integrable_exp_mul _
  have hb : (∫ ω, exp (2 * √t * f ω) ∂μ) ≤ exp (H.eval p.1 p.2 * (2*√t)^2 / 2) := by
    have hb' := hm.mgf_le (2 * √t)
    rw [Real.coe_toNNReal _ (hn _ _)] at hb'
    exact hb'
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le), ← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq ?_
  rw [← exp_add, mul_pow, Real.sq_sqrt ht]
  congr 1
  simp only [u, PlaneForm.shifted, PlaneForm.eval]
  ring

theorem PlanarMGF.exponential [IsProbabilityMeasure μ] (h : PlanarMGF μ Z H)
    (hz : Measurable Z) (hn : ∀ x y, 0 ≤ H.eval x y)
    (b : ℂ) {t : ℝ} (ht : 0 ≤ t) (hp : (H.shifted t).mat.PosDef) :
    (∫⁻ ω, ENNReal.ofReal (π * exp (t * ‖b + Z ω‖ ^ 2)) ∂μ) ≤
      ENNReal.ofReal (π / √(H.shifted t).determinant *
        exp (t * (H.shifted t).inverseForm b.re b.im)) := by
  let D := H.shifted t
  have hy : 0 < D.yy := hp.diag_pos (i := 1)
  have hd : 0 < D.determinant := by rw [← PlaneForm.det_mat]; exact hp.det_pos
  have hswap : Measurable (Function.uncurry (fun ω (p : ℝ × ℝ) => tilt t (b + Z ω) p)) := by
    unfold Function.uncurry tilt
    fun_prop
  simp_rw [← tilt_integral ht]
  rw [lintegral_lintegral_swap hswap.aemeasurable]
  refine (lintegral_mono (tilt_average h hn b ht)).trans_eq ?_
  rw [D.gaussian_integral hy hd]
  have he : D.inverseForm (√t*b.re) (√t*b.im) = t * D.inverseForm b.re b.im := by
    unfold PlaneForm.inverseForm
    rw [mul_pow, mul_pow, sq_sqrt ht]
    have hroot := sq_sqrt ht
    rw [show 2 * D.xy * (√t*b.re) * (√t*b.im) = 2 * D.xy * (√t)^2 * b.re * b.im by ring,
      hroot]
    ring
  rw [he]

end RSFBase.NoiseAnalysis

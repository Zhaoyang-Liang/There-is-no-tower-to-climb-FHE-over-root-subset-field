import Artifact.Support.NoiseAnalysis.Moments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The conditional RMS prediction for complete pairs (U32)

The correlation assumptions are those of the prediction. No assertion
about the experimental distribution is inferred from the samples.
-/

namespace RSF
open MeasureTheory
open scoped ComplexConjugate

theorem uniform_component_second :
    (∫ x : ℝ in (-0.3)..0.3, x ^ 2) / (0.3 - (-0.3)) = 0.03 := by
  rw [integral_pow]
  norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem square_input_second (z : Ω → ℂ)
    (hi : MemLp z 2 μ)
    (hr : (∫ ω, (z ω).re ^ 2 ∂μ) = (∫ x : ℝ in (-0.3)..0.3, x ^ 2) / (0.3 - (-0.3)))
    (hj : (∫ ω, (z ω).im ^ 2 ∂μ) = (∫ x : ℝ in (-0.3)..0.3, x ^ 2) / (0.3 - (-0.3))) :
    ∫ ω, ‖z ω‖ ^ 2 ∂μ = 0.06 := by
  have he (ω) : ‖z ω‖ ^ 2 = (z ω).re ^ 2 + (z ω).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have h₁ : MemLp (fun ω => (z ω).re) 2 μ :=
    hi.norm.mono' hi.aestronglyMeasurable.re (Filter.Eventually.of_forall fun ω => by
      simpa using Complex.abs_re_le_norm (z ω))
  have h₂ : MemLp (fun ω => (z ω).im) 2 μ :=
    hi.norm.mono' hi.aestronglyMeasurable.im (Filter.Eventually.of_forall fun ω => by
      simpa using Complex.abs_im_le_norm (z ω))
  simp_rw [he]
  rw [integral_add (h₁.integrable_mul h₁ |>.congr (by filter_upwards with ω; simp [sq]))
    (h₂.integrable_mul h₂ |>.congr (by filter_upwards with ω; simp [sq])), hr, hj,
    uniform_component_second]
  norm_num

theorem paired_mean_square (z e f : Ω → ℂ)
    (hi : MemLp (fun ω => z ω * e ω) 2 μ) (hf : MemLp f 2 μ)
    (hunc : (∫ ω, ‖z ω‖ ^ 2 * ‖e ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖z ω‖ ^ 2 ∂μ) * ∫ ω, ‖e ω‖ ^ 2 ∂μ)
    (heq : (∫ ω, ‖f ω‖ ^ 2 ∂μ) = ∫ ω, ‖e ω‖ ^ 2 ∂μ)
    (hcross : (∫ ω, z ω * e ω * conj (f ω) ∂μ).re = 0) :
    ∫ ω, ‖2 * z ω * e ω + f ω‖ ^ 2 ∂μ =
      (1 + 4 * ∫ ω, ‖z ω‖ ^ 2 ∂μ) * ∫ ω, ‖e ω‖ ^ 2 ∂μ := by
  have h₁ : Integrable (fun ω => ‖z ω‖ ^ 2 * ‖e ω‖ ^ 2) μ := by
    simpa only [norm_mul, mul_pow] using
      (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  have h₂ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have h₃ : Integrable (fun ω => z ω * e ω * conj (f ω)) μ := hi.integrable_mul hf.star
  have he (ω) : ‖2 * z ω * e ω + f ω‖ ^ 2 =
      4 * (‖z ω‖ ^ 2 * ‖e ω‖ ^ 2) + ‖f ω‖ ^ 2 +
      4 * RCLike.re (z ω * e ω * conj (f ω)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    rw [show 2 * z ω * e ω * conj (f ω) = z ω * e ω * conj (f ω) +
      z ω * e ω * conj (f ω) by ring, Complex.add_re]
    simp only [norm_mul, mul_pow, Complex.norm_ofNat, RCLike.re_to_complex]
    ring
  have h₄ : Integrable (fun ω => 4 * (‖z ω‖ ^ 2 * ‖e ω‖ ^ 2) + ‖f ω‖ ^ 2) μ :=
    (h₁.const_mul _).add h₂
  simp_rw [he]
  rw [integral_add h₄ (h₃.re.const_mul _), integral_add (h₁.const_mul _) h₂,
    integral_const_mul, integral_const_mul, integral_re h₃, hunc, heq]
  change _ + 4 * (∫ ω, z ω * e ω * conj (f ω) ∂μ).re = _
  rw [hcross]
  ring

theorem predicted_loss {v : ℝ} (hv : 0 < v) :
    Real.logb 2 (√((1 + 4 * 0.06) * v) / √v) = (1 / 2 : ℝ) * Real.logb 2 1.24 := by
  rw [show (1:ℝ) + 4 * 0.06 = 1.24 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1.24),
    mul_div_cancel_right₀ _ (by positivity : √v ≠ 0), Real.logb, Real.log_sqrt (by norm_num),
    Real.logb]
  ring

theorem predicted_loss_rounds :
    0.1545 < (1 / 2 : ℝ) * Real.logb 2 1.24 ∧
      (1 / 2 : ℝ) * Real.logb 2 1.24 < 0.1555 := by
  have h₁ : (2:ℝ)^309 < 1.24^1000 := by
    rw [show (1.24:ℝ) = 31/25 by norm_num, div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast (show (2:ℕ)^309 * 25^1000 < 31^1000 by decide +kernel)
  have h₂ : (1.24:ℝ)^1000 < 2^311 := by
    rw [show (1.24:ℝ) = 31/25 by norm_num, div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast (show (31:ℕ)^1000 < 2^311 * 25^1000 by decide +kernel)
  have h₂' : Real.logb 2 2 = 1 :=
    (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by norm_num)).mpr (by simp)
  have ha := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) h₁
  have hb := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) h₂
  rw [Real.logb_pow, Real.logb_pow, h₂'] at ha hb
  constructor <;> linarith

end RSF

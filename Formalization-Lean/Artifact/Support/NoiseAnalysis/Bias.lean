import Artifact.Support.NoiseAnalysis.Moments

/-! # Deterministic bias and positive scaling -/

namespace RSFBase.NoiseAnalysis
open MeasureTheory
open scoped ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℂ}

theorem biased_secondMoment (b : ℂ) (hz : MemLp Z 2 μ) (hc : ∫ ω, Z ω ∂μ = 0) :
    ∫ ω, ‖b + Z ω‖ ^ 2 ∂μ = ‖b‖ ^ 2 + ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  have hi := (hz.integrable (by norm_num)).mul_const (conj b)
  have h2 := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have he (ω : Ω) : ‖b + Z ω‖ ^ 2 = ‖b‖ ^ 2 + ‖Z ω‖ ^ 2 +
      2 * RCLike.re (Z ω * conj b) := by
    rw [add_comm b, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, add_comm (‖Z ω‖ ^ 2)]
    rfl
  simp_rw [he]
  have hh : Integrable (fun ω => ‖b‖ ^ 2 + ‖Z ω‖ ^ 2) μ := (integrable_const _).add h2
  rw [integral_add hh (hi.re.const_mul _),
    integral_add (integrable_const _) h2, integral_const_mul, integral_re hi, integral_mul_const,
    hc, zero_mul]
  simp

theorem biased_scaled_secondMoment (b : ℂ) (Δ : ℝ) (hz : MemLp Z 2 μ)
    (hc : ∫ ω, Z ω ∂μ = 0) :
    ∫ ω, ‖b + Z ω / Δ‖ ^ 2 ∂μ = ‖b‖ ^ 2 + (∫ ω, ‖Z ω‖ ^ 2 ∂μ) / Δ ^ 2 := by
  have hi : MemLp (fun ω => Z ω / (Δ:ℂ)) 2 μ := by
    simpa only [div_eq_mul_inv] using hz.mul_const (Δ : ℂ)⁻¹
  rw [biased_secondMoment b hi (by rw [integral_div, hc, zero_div])]
  simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, integral_div]

theorem scaled_exceeds (b z : ℂ) {Δ t : ℝ} (hΔ : 0 < Δ) (h : t < ‖b + z / Δ‖) :
    Δ * (t - ‖b‖) < ‖z‖ := by
  have ht := h.trans_le (norm_add_le _ _)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le] at ht
  rw [mul_comm, ← lt_div_iff₀ hΔ]
  linarith

end RSFBase.NoiseAnalysis

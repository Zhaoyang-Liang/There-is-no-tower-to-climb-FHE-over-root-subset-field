import Artifact.Support.NoiseAnalysis.BalancedProjection
import Artifact.Support.NoiseAnalysis.TailBounds
import Mathlib.Probability.Moments.SubGaussian

/-! # Real and complex tails under a joint exponential moment bound

The proxy S need not be the covariance. SubgaussianRows uses the
original measure. No independence is required between coordinates.
-/

noncomputable section
namespace RSFBase.NoiseAnalysis
open ProbabilityTheory MeasureTheory Matrix
open scoped NNReal

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → I → ℝ} {S : Matrix I I ℝ}

def SubgaussianRows (μ : Measure Ω) (X : Ω → I → ℝ) (S : Matrix I I ℝ) : Prop :=
  ∀ u : I → ℝ, HasSubgaussianMGF (fun ω => u ⬝ᵥ X ω) (quad S u).toNNReal μ

/-- Finiteness is explicit because a nonintegrable Bochner integral is defined as zero. -/
theorem SubgaussianRows.of_exp (hS : S.PosSemidef)
    (hi : ∀ u : I → ℝ, Integrable (fun ω => Real.exp (u ⬝ᵥ X ω)) μ)
    (hb : ∀ u : I → ℝ, ∫ ω, Real.exp (u ⬝ᵥ X ω) ∂μ ≤ Real.exp (quad S u / 2)) :
    SubgaussianRows μ X S := by
  intro u
  constructor
  · intro t
    simpa only [smul_dotProduct, smul_eq_mul] using hi (t • u)
  · intro t
    have he : quad S (t • u) = quad S u * t ^ 2 := by
      rw [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, quad]
      ring
    have h := hb (t • u)
    simp only [he, smul_dotProduct, smul_eq_mul] at h
    rw [Real.coe_toNNReal _ (quad_nonneg hS u)]
    exact h

/-- Strict upper-tail bound with a separate zero-proxy case. -/
def gaussianTail (k v t : ℝ) : ℝ := if v = 0 then 0 else k * Real.exp (-t^2 / (2 * v))

theorem gaussianTail_nonneg {k : ℝ} (hk : 0 ≤ k) (v t : ℝ) : 0 ≤ gaussianTail k v t := by
  unfold gaussianTail
  split <;> positivity

private theorem subgaussian_event [IsFiniteMeasure μ] {Y : Ω → ℝ} {v t : ℝ}
    (h : HasSubgaussianMGF Y v.toNNReal μ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (bad : Set Ω) (hbad : ∀ ω ∈ bad, t ≤ |Y ω|) (hzero : ∀ ω, Y ω = 0 → ω ∉ bad) :
    μ.real bad ≤ gaussianTail 2 v t := by
  unfold gaussianTail
  split
  next he =>
    subst v
    rw [Real.toNNReal_zero] at h
    have ha : ∀ᵐ ω ∂μ, ω ∉ bad := by
      filter_upwards [h.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      exact hzero ω hω
    have hz : μ bad = 0 := by simpa using ae_iff.mp ha
    simp [Measure.real, hz]
  next =>
    have h₁ := h.measure_ge_le ht
    have h₂ := h.neg.measure_ge_le ht
    rw [Real.coe_toNNReal _ hv] at h₁ h₂
    rw [two_mul]
    refine le_trans (b := μ.real {ω | t ≤ Y ω} + μ.real {ω | t ≤ (-Y) ω}) ?_
      (add_le_add h₁ h₂)
    apply fail_two μ
    intro ω ha hb
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, not_le] at ha hb
    exact fun hw => (hbad ω hw).not_gt (abs_lt.mpr ⟨neg_lt.mp hb, ha⟩)

theorem subgaussian_abs [IsFiniteMeasure μ] {Y : Ω → ℝ} {v t : ℝ}
    (h : HasSubgaussianMGF Y v.toNNReal μ) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    μ.real {ω | t < |Y ω|} ≤ gaussianTail 2 v t :=
  subgaussian_event h hv ht _ (fun _ hw => le_of_lt hw)
    (fun _ hw => by simp [hw, ht])

theorem subgaussian_abs_ge [IsFiniteMeasure μ] {Y : Ω → ℝ} {v t : ℝ}
    (h : HasSubgaussianMGF Y v.toNNReal μ) (hv : 0 ≤ v) (ht : 0 < t) :
    μ.real {ω | t ≤ |Y ω|} ≤ gaussianTail 2 v t :=
  subgaussian_event h hv ht.le _ (fun _ hw => hw) (fun _ hw => by simp [hw, ht])

theorem norm_le_of_parts {z : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hre : |z.re| ≤ t / √2) (him : |z.im| ≤ t / √2) : ‖z‖ ≤ t := by
  have hs : (t / √2) ^ 2 = t ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have f {a : ℝ} (h : |a| ≤ t / √2) : a ^ 2 ≤ t ^ 2 / 2 :=
    (sq_abs a).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg a) h 2).trans_eq hs)
  apply (sq_le_sq₀ (norm_nonneg _) ht).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [f hre, f him]

theorem SubgaussianRows.complex_tail [IsFiniteMeasure μ]
    (h : SubgaussianRows μ X S) (hS : S.PosSemidef) (a : I → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < ‖project a (X ω)‖} ≤ gaussianTail 4 (rowQuadratic a S) t := by
  obtain ⟨b, he, hr, hi⟩ := balanced_projection a S
  have hr' := h (fun i => (b i).re)
  have hi' := h (fun i => (b i).im)
  rw [hr] at hr'
  rw [hi] at hi'
  have hv := div_nonneg (rowQuadratic_nonneg a hS) (by norm_num : (0:ℝ) ≤ 2)
  have ht' : 0 ≤ t / √2 := by positivity
  have h₁ := subgaussian_abs hr' hv ht'
  have h₂ := subgaussian_abs hi' hv ht'
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq ?_)
  · apply fail_two μ
    intro ω hω hω'
    simp only [Set.mem_ofPred_eq, not_lt] at hω hω' ⊢
    rw [← he (X ω)]
    apply norm_le_of_parts ht
    · rw [project_re]; exact hω
    · rw [project_im]; exact hω'
  · have ht2 : -(t / √2)^2 / (2 * (rowQuadratic a S / 2)) =
        -t^2 / (2 * rowQuadratic a S) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      ring
    simp only [gaussianTail, ht2, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
    split <;> ring

end RSFBase.NoiseAnalysis

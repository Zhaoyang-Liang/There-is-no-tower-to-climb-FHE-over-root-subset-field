import Artifact.Support.NoiseAnalysis.IndependentMoments
import Artifact.Support.NoiseAnalysis.Adaptive

/-! # Repeated sources at multiple layers

In moment and MGF statements, μ may itself be a fixed conditional law.
Any independence must hold for that law. The pathwise bound is separate.
-/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory ProbabilityTheory Matrix
variable {Ω I J K D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [Fintype J] [Fintype D]

theorem independent_isotropic [DecidableEq I] [IsProbabilityMeasure μ]
    {Y : J → Ω → I → ℝ} (a : J → I → ℂ) (h : iIndepFun Y μ)
    (hz : ∀ j i, MemLp (fun ω => Y j ω i) 2 μ) (hc : ∀ j i, ∫ ω, Y j ω i ∂μ = 0)
    {τ : J → ℝ} (hv : ∀ j i k, covariance (fun ω => Y j ω i) (fun ω => Y j ω k) μ =
      if i = k then τ j ^ 2 else 0) :
    ∫ ω, ‖∑ j, project (a j) (Y j ω)‖ ^ 2 ∂μ = ∑ j, τ j ^ 2 * ∑ i, ‖a j i‖ ^ 2 := by
  classical
  have hs := independent_project_secondMoment a h hz hc
    (S := fun j => diagonal fun _ => τ j ^ 2) (by simpa only [diagonal_apply] using hv)
  exact hs.trans (Finset.sum_congr rfl fun j _ => rowQuadratic_diag _ _)

variable {L : D → Type*} [∀ d, Fintype (L d)]
    (P : ∀ d, Matrix K (L d) ℂ) (B : ∀ d, J → Matrix (L d) I ℂ)

/-- Sum paths for each distinct source before taking norms or second moments. -/
def collected (k : K) (j : J) : I → ℂ := (∑ d, P d * B d j) k

theorem collect_sources (k : K) (x : J → I → ℝ) :
    (∑ d, ∑ j, (P d *ᵥ (B d j *ᵥ fun i => (x j i : ℂ))) k) =
      ∑ j, project (collected P B k j) (x j) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = ((∑ d, P d * B d j) *ᵥ fun i => (x j i : ℂ)) k
  simp only [sum_mulVec, mulVec_mulVec, Finset.sum_apply]

/-- Bound a fixed row with at most n nonzero entries of magnitude ≤ w. -/
theorem sparse_row (a : I → ℂ) (s : Finset I) {n : ℕ} {w : ℝ}
    (hn : s.card ≤ n) (hs : ∀ i ∉ s, a i = 0) (hw : ∀ i ∈ s, ‖a i‖ ≤ w) :
    ∑ i, ‖a i‖ ^ 2 ≤ n * w ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [hs i hi])]
  refine (Finset.sum_le_card_nsmul _ _ (w ^ 2) fun i hi =>
    pow_le_pow_left₀ (norm_nonneg _) (hw i hi) 2).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg _)

/-- One deterministic bound for all layers at a sample satisfying the common event.
The denominator can include a different divisor and scale at each layer. -/
theorem adaptive_paths [Fintype K] (P : D → K → ℂ) (z : J → K → ℂ)
    (d : D → J → K → ℂ) (q : D → ℝ) (hq : ∀ l, 0 < q l)
    (U : K → ℝ) (hz : ∀ (k : K) (w : J → ℂ),
      ‖∑ j, w j * z j k‖ ≤ U k * ∑ j, ‖w j‖) :
    ‖∑ l, ∑ k, P l k * (∑ j, d l j k * z j k) / (q l : ℂ)‖ ≤
      ∑ l, ∑ k, ‖P l k‖ * U k / q l * ∑ j, ‖d l j k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq l).le]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hz k fun j => d l j k) (norm_nonneg _)) (hq l).le).trans_eq ?_
  ring

end RSFBase.NoiseAnalysis

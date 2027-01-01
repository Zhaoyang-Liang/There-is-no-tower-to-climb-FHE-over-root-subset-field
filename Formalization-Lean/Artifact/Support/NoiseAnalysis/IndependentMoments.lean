import Artifact.Support.NoiseAnalysis.Moments
import Mathlib.Probability.Independence.Integration

/-! # Exact second moments of independent vector contributions -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype I]

theorem sum_mean_square {Z : I → Ω → ℂ} (h : iIndepFun Z μ)
    (hz : ∀ i, MemLp (Z i) 2 μ) (hc : ∀ i, ∫ ω, Z i ω ∂μ = 0) :
    ∫ ω, ‖∑ i, Z i ω‖ ^ 2 ∂μ = ∑ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ := by
  let Y : Ω → I → ℂ := fun ω i => Z i ω
  have hoff (i j : I) (hij : i ≠ j) : secondMoment μ Y i j = 0 := by
    have hd := (h.indepFun hij).comp (measurable_id (α := ℂ)) Complex.continuous_conj.measurable
    have ha := hd.integral_mul_eq_mul_integral (hz i).aestronglyMeasurable
      (hz j).star.aestronglyMeasurable
    change (∫ ω, Z i ω * conj (Z j ω) ∂μ) =
      (∫ ω, Z i ω ∂μ) * ∫ ω, conj (Z j ω) ∂μ at ha
    rw [hc, zero_mul] at ha
    exact ha
  let A : Matrix Unit I ℂ := Matrix.of fun _ _ => 1
  have he := congrArg (fun B => B () ()) (secondMoment_map (μ := μ) (X := Y) A hz)
  rw [secondMoment_diag, mul_apply] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have hY (ω) : (A *ᵥ Y ω) () = ∑ i, Z i ω := by simp [mulVec, dotProduct, A, Y]
  simp_rw [hY] at he
  refine he.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_apply, Finset.sum_eq_single j, secondMoment_diag]
  · simp [A, Y]
  · intro i _ hij; rw [hoff _ _ hij, mul_zero]
  · simp

theorem project_measurable (a : I → ℂ) : Measurable (project a) := by
  unfold project
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i))

theorem independent_project_secondMoment [IsProbabilityMeasure μ] [Fintype J]
    (a : J → I → ℂ) {Y : J → Ω → I → ℝ} (h : iIndepFun Y μ)
    (hz : ∀ j i, MemLp (fun ω => Y j ω i) 2 μ) (hc : ∀ j i, ∫ ω, Y j ω i ∂μ = 0)
    {S : J → Matrix I I ℝ} (hS : ∀ j i k,
      covariance (fun ω => Y j ω i) (fun ω => Y j ω k) μ = S j i k) :
    ∫ ω, ‖∑ j, project (a j) (Y j ω)‖ ^ 2 ∂μ = ∑ j, rowQuadratic (a j) (S j) := by
  have hd := h.comp (fun j => project (a j)) (fun j => project_measurable _)
  exact (sum_mean_square hd (fun j => project_memLp _ (hz j))
    (fun j => project_centered _ (hz j) (hc j))).trans (Finset.sum_congr rfl fun j _ =>
      project_secondMoment _ (hz j) (hc j) (hS j))

end RSFBase.NoiseAnalysis

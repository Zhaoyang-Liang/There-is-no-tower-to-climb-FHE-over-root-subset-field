import Artifact.Support.NoiseAnalysis.TailBounds
import Artifact.Support.HomomorphicEncryption.RawPhase

/-! # Tail bounds for an arbitrary additional processing error (U22) -/

namespace RSF
open RSFBase.NoiseAnalysis RSFBase.HomomorphicEncryption MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem product_tail (x y : ℂ) (e f a : Ω → ℂ) (u v w : ℝ) :
    μ.real {ω | ‖x‖ * v + ‖y‖ * u + u * v + w < ‖rawProductError x y (e ω) (f ω) + a ω‖} ≤
      μ.real {ω | u < ‖e ω‖} + μ.real {ω | v < ‖f ω‖} + μ.real {ω | w < ‖a ω‖} := by
  apply fail_three μ
  intro ω he hf ha
  exact not_lt.mpr (norm_rawProductError_add_le x y (le_of_not_gt he) (le_of_not_gt hf)
    (le_of_not_gt ha))

theorem square_tail (x : ℂ) (e a : Ω → ℂ) (u w : ℝ) :
    μ.real {ω | 2 * ‖x‖ * u + u ^ 2 + w < ‖rawProductError x x (e ω) (e ω) + a ω‖} ≤
      μ.real {ω | u < ‖e ω‖} + μ.real {ω | w < ‖a ω‖} := by
  apply fail_two μ
  intro ω he ha
  exact not_lt.mpr (norm_rawSquareError_add_le x (le_of_not_gt he) (le_of_not_gt ha))

end RSF

import Artifact.Support.NoiseAnalysis.Moments
import Artifact.Article.Certificates.SchurRowFactors
import Artifact.Article.Bases.IntegralEvaluation

/-! # Slot second moments and the real-input norm (L32) -/

namespace RSF
open RSFBase NoiseAnalysis Matrix MeasureTheory ProbabilityTheory Set

theorem slot_sensitivity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k m : ℕ} (h : k ≤ m) (v : Fin m → ℂ) (T : powersetCard (Fin m) k)
    (X : Ω → powersetCard (Fin m) k → ℝ) (τ : ℝ)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (h₀ : ∀ i, ∫ ω, X ω i ∂μ = 0)
    (hc : ∀ i j, covariance (fun ω => X ω i) (fun ω => X ω j) μ =
      diagonal (fun _ => τ ^ 2) i j) :
    let S := schurMatrix h v
    (∀ A ∈ ({monomialMatrix h v, S} : Set _),
      ∫ ω, ‖(A *ᵥ (fun i => (X ω i : ℂ))) T‖ ^ 2 ∂μ = τ ^ 2 * ∑ i, ‖A T i‖ ^ 2) ∧
    ‖realRowOperator (S T)‖ ^ 2 = ((∑ i, ‖S T i‖ ^ 2) + ‖∑ i, S T i ^ 2‖) / 2 :=
  ⟨fun A _ => project_isotropic (A T) hX h₀ hc, norm_realRowOperator_sq _⟩

end RSF

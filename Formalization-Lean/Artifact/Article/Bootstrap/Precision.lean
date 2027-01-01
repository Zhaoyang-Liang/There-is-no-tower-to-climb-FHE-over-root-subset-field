import Artifact.Support.NoiseAnalysis.Precision

/-! # Prescribed failure probability and slotwise precision (T4) -/

noncomputable section
namespace RSF
open RSFBase.NoiseAnalysis MeasureTheory Matrix

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → I → ℝ} {S : Matrix I I ℝ} {G : Set Ω}
    {D : Finset J} {e : J → Ω → ℂ} {b : J → ℂ} {a : J → I → ℂ} {d : J → ℝ}

theorem precision_target (hD : D.Nonempty) (hS : S.PosSemidef)
    (hi : ∀ u : I → ℝ, Integrable (fun ω => Real.exp (u ⬝ᵥ X ω)) μ)
    (hb : ∀ u : I → ℝ, ∫ ω, Real.exp (u ⬝ᵥ X ω) ∂μ ≤ Real.exp (quad S u / 2))
    (he : ∀ j ∈ D, ∀ ω ∈ G, ‖e j ω - b j - project (a j) (X ω)‖ ≤ d j)
    {δ δ₀ : ℝ} (hG : μ.real Gᶜ ≤ δ₀) (hδ : 0 < δ) (h₁ : δ < 1 - δ₀) :
    let B := D.sup' hD fun j => ‖b j‖ + d j + radius D.card δ (rowQuadratic (a j) S)
    μ.real {ω | B < D.sup' hD (fun j => ‖e j ω‖)} ≤ δ₀ + δ := by
  intro B
  have he' : ∀ j ∈ D, ApproxOn G (e j) (fun ω => b j + project (a j) (X ω)) (d j) :=
    fun j hj ω hω => by simpa only [sub_sub] using he j hj ω hω
  have h₀ := measureReal_nonneg.trans hG
  refine (measureReal_mono ?_).trans
    ((SubgaussianRows.of_exp hS hi hb).precision hS he' hG hδ (by linarith)
      (B := B) (fun j hj => Finset.le_sup'
        (fun i => ‖b i‖ + d i + radius D.card δ (rowQuadratic (a i) S)) hj))
  intro ω hω
  by_contra hn
  exact (not_lt.mpr ((Finset.sup'_le_iff hD _).mpr
    (fun j hj => le_of_not_gt fun h => hn ⟨j, hj, h⟩))) hω

/-- At a fixed precision, charge each slot separately and cap its tail at one. -/
theorem precision_bits (h : SubgaussianRows μ X S) (hS : S.PosSemidef)
    (he : ∀ j ∈ D, ApproxOn G (e j) (fun ω => b j + project (a j) (X ω)) (d j))
    {δ₀ : ℝ} (hG : μ.real Gᶜ ≤ δ₀) (p : ℝ)
    (ht : ∀ j ∈ D, 0 < (2:ℝ) ^ (-p) - ‖b j‖ - d j) :
    μ.real {ω | ∃ j ∈ D, (2:ℝ) ^ (-p) < ‖e j ω‖} ≤ δ₀ +
      ∑ j ∈ D, min 1 (gaussianTail 4 (rowQuadratic (a j) S) ((2:ℝ) ^ (-p) - ‖b j‖ - d j)) := by
  refine (h.simultaneous hS he (t := fun j => (2:ℝ) ^ (-p) - ‖b j‖ - d j)
    (fun j hj => (ht j hj).le) ?_).trans (add_le_add hG le_rfl)
  intro j _
  linarith

end RSF

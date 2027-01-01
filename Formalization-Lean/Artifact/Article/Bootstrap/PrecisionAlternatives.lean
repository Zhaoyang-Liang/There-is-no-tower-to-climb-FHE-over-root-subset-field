import Artifact.Support.NoiseAnalysis.QuadraticTail
import Artifact.Support.NoiseAnalysis.Directions
import Artifact.Article.Bootstrap.Precision

/-! # Per-slot alternatives for the precision estimate (P8) -/

noncomputable section
namespace RSF
open RSFBase NoiseAnalysis MeasureTheory Matrix Real

variable {Ω I : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → I → ℝ} {S : Matrix I I ℝ} {G : Set Ω}
    {e : Ω → ℂ} {b : ℂ} {a : I → ℂ} {d : ℝ}

theorem directional_slot (h : SubgaussianRows μ X S) (hs : S.PosSemidef)
    (he : ApproxOn G e (fun ω => b + project a (X ω)) d)
    {M : ℕ} (hM : 3 ≤ M) {B : ℝ} (ht : 0 < B - ‖b‖ - d) :
    let H := planeProxy a S
    let t := B - ‖b‖ - d
    μ.real (G ∩ {ω | B < ‖e ω‖}) ≤ directionalSum H M t ∧
      directionalSum H M t ≤ M * gaussianTail 1 H.largest (t * cos (π/M)) := by
  refine ⟨(measureReal_mono ?_ (measure_ne_top μ _)).trans (h.directions hs a hM ht),
    directionalSum_le _ hs _ _⟩
  rintro ω ⟨hg,hw⟩
  have he' := he.norm_le hg (norm_add_le _ _)
  simp only [Set.mem_ofPred_eq] at hw ⊢
  linarith

theorem quadratic_slot (h : SubgaussianRows μ X S) (hs : S.PosSemidef) (hx : Measurable X)
    (he : ApproxOn G e (fun ω => b + project a (X ω)) d) {B : ℝ} (hr : 0 < B - d) :
    μ.real (G ∩ {ω | B < ‖e ω‖}) ≤ quadraticInf (planeProxy a S) b (B - d) := by
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (h.quadratic hs hx a b hr.le)
  rintro ω ⟨hg,hw⟩
  have he' := he.norm_le hg le_rfl
  simp only [Set.mem_ofPred_eq] at hw ⊢
  linarith

theorem quadratic_matrix_formula (H : PlaneForm) (b : ℂ) (r t : ℝ)
    (hp : (H.shifted t).mat.PosDef) :
    let D := 1 - (2*t) • H.mat
    let u := ![b.re,b.im]
    quadraticBound H b r t = exp (-t*r^2 + t * (u ⬝ᵥ D⁻¹ *ᵥ u)) / √D.det := by
  intro D u
  have hd : 0 < (H.shifted t).determinant := by rw [← PlaneForm.det_mat]; exact hp.det_pos
  rw [quadraticBound, PlaneForm.inverseForm_eq _ _ _ hd.ne', ← PlaneForm.det_mat, PlaneForm.shifted_mat]

end RSF

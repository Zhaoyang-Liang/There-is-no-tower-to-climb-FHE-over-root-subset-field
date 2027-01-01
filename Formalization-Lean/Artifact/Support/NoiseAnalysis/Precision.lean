import Artifact.Support.NoiseAnalysis.Subgaussian

/-! # Simultaneous precision under an unconditional exponential moment bound -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory Matrix

/-- Radius for one of n complex outputs with total linear failure budget δ. -/
def radius (n : ℕ) (δ v : ℝ) := √(2 * v * Real.log (4 * n / δ))

theorem radius_tail {n : ℕ} (hn : 0 < n) {δ v : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hv : 0 ≤ v) : gaussianTail 4 v (radius n δ v) ≤ δ / n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : 1 ≤ 4 * (n:ℝ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hh := Real.log_nonneg h
  unfold gaussianTail
  split
  · positivity
  next hne =>
    have hp := lt_of_le_of_ne hv (Ne.symm hne)
    unfold radius
    rw [Real.sq_sqrt (by positivity), neg_div,
      mul_div_cancel_left₀ _ (by positivity : 2 * v ≠ 0), Real.exp_neg,
      Real.exp_log (by positivity : (0:ℝ) < 4 * n / δ)]
    exact le_of_eq (by rw [inv_div]; field_simp)

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → I → ℝ} {S : Matrix I I ℝ} {G : Set Ω}
    {D : Finset J} {e : J → Ω → ℂ} {b : J → ℂ} {a : J → I → ℂ} {d : J → ℝ}

/-- A common output target, with arbitrary per-output margins. -/
theorem SubgaussianRows.simultaneous (h : SubgaussianRows μ X S) (hS : S.PosSemidef)
    (he : ∀ j ∈ D, ApproxOn G (e j) (fun ω => b j + project (a j) (X ω)) (d j))
    {t : J → ℝ} {B : ℝ} (ht : ∀ j ∈ D, 0 ≤ t j)
    (hB : ∀ j ∈ D, ‖b j‖ + d j + t j ≤ B) :
    μ.real {ω | ∃ j ∈ D, B < ‖e j ω‖} ≤ μ.real Gᶜ +
      ∑ j ∈ D, min 1 (gaussianTail 4 (rowQuadratic (a j) S) (t j)) := by
  let f := fun j => {ω | t j < ‖project (a j) (X ω)‖}
  refine (many_outputs μ D _ f ?_).trans (add_le_add le_rfl ?_)
  · rintro ω hG ⟨j, hj, hw⟩
    refine ⟨j, hj, ?_⟩
    change t j < ‖project (a j) (X ω)‖
    refine lt_of_not_ge fun hle => ?_
    have hi := (he j hj).norm_le hG
      ((norm_add_le _ _).trans (add_le_add le_rfl hle))
    exact hw.not_ge (hi.trans (by linarith [hB j hj]))
  · exact Finset.sum_le_sum fun j hj =>
      le_min measureReal_le_one (h.complex_tail hS (a j) (ht j hj))

theorem SubgaussianRows.precision (h : SubgaussianRows μ X S) (hS : S.PosSemidef)
    (he : ∀ j ∈ D, ApproxOn G (e j) (fun ω => b j + project (a j) (X ω)) (d j))
    {δ δ₀ B : ℝ} (hG : μ.real Gᶜ ≤ δ₀) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hB : ∀ j ∈ D, ‖b j‖ + d j + radius D.card δ (rowQuadratic (a j) S) ≤ B) :
    μ.real {ω | ∃ j ∈ D, B < ‖e j ω‖} ≤ δ₀ + δ := by
  refine (h.simultaneous hS he (t := fun j => radius D.card δ (rowQuadratic (a j) S))
    (fun _ _ => Real.sqrt_nonneg _) hB).trans (add_le_add hG ?_)
  rcases D.eq_empty_or_nonempty with hD | hD
  · subst D; simpa using hδ.le
  have hn := Finset.card_pos.mpr hD
  refine (Finset.sum_le_card_nsmul _ _ (δ / D.card) fun j _ =>
    (min_le_right _ _).trans (radius_tail hn hδ h₁ (rowQuadratic_nonneg (a j) hS))).trans_eq ?_
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (D.card : ℝ) ≠ 0)]

end RSFBase.NoiseAnalysis

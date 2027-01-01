import Artifact.Support.NoiseAnalysis.IndependentRows
import Artifact.Support.NoiseAnalysis.Precision

/-! # One event for all linear combinations, including adaptive weights -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory Matrix

variable {I J K Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem IsotropicMGF.complex_tail {X : Ω → I → ℝ} {v : ℝ}
    (h : IsotropicMGF μ X v) (hv : 0 ≤ v) (a : I → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < ‖project a (X ω)‖} ≤ gaussianTail 4 (v * ∑ i, ‖a i‖ ^ 2) t := by
  classical
  have hd : (diagonal (fun _ : I => v)).PosSemidef := .diagonal (fun _ => hv)
  have hh : SubgaussianRows μ X (diagonal (fun _ : I => v)) := by
    intro u
    rw [quad_diagonal, ← Finset.mul_sum]
    exact h u
  rw [← rowQuadratic_diag]
  exact hh.complex_tail hd a ht

theorem weighted_sum_le (x d : J → ℂ) {U : ℝ} (h : ∀ j, ‖x j‖ ≤ U) :
    ‖∑ j, d j * x j‖ ≤ U * ∑ j, ‖d j‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_comm U]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

def rowThreshold (n : ℕ) (δ v : ℝ) (a : I → ℂ) :=
  √(∑ i, ‖a i‖ ^ 2) * √(2 * v * Real.log (4 * n / δ))

theorem rowThreshold_eq (n : ℕ) (δ v : ℝ) (a : I → ℂ) :
    rowThreshold n δ v a = radius n δ (v * ∑ i, ‖a i‖ ^ 2) := by
  unfold rowThreshold radius
  rw [← Real.sqrt_mul (by positivity : 0 ≤ ∑ i, ‖a i‖ ^ 2)]
  congr 1
  ring

/-- The exceptional event uses only marginal laws. No independence between
the blocks is required. Inside the good set, d can be chosen after seeing ω. -/
theorem simultaneous_rows [Fintype K] {Y : J → Ω → I → ℝ} {v δ : ℝ}
    (hv : 0 ≤ v) (hs : ∀ j, IsotropicMGF μ (Y j) v)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (a : K → I → ℂ) :
    let U := fun k => rowThreshold (Fintype.card K * Fintype.card J) δ v (a k)
    μ.real {ω | ¬∀ (k : K) (d : J → ℂ), ‖∑ j, d j * project (a k) (Y j ω)‖ ≤
      U k * ∑ j, ‖d j‖} ≤ δ := by
  intro U
  let n := Fintype.card K * Fintype.card J
  let f := fun p : K × J => {ω | U p.1 < ‖project (a p.1) (Y p.2 ω)‖}
  have hcard : (Finset.univ : Finset (K × J)).card = n := by simp [n]
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le Finset.univ f).trans ?_)
  · intro ω hω
    by_contra hn
    apply hω
    intro k d
    apply weighted_sum_le
    intro j
    exact le_of_not_gt fun h => hn (Set.mem_iUnion₂.mpr ⟨(k,j), Finset.mem_univ _, h⟩)
  · refine (Finset.sum_le_card_nsmul _ _ (δ / n) ?_).trans ?_
    · intro p _
      have hn : 0 < n := by
        rw [← hcard]
        exact Finset.card_pos.mpr ⟨p, Finset.mem_univ _⟩
      dsimp only [f, U]
      rw [rowThreshold_eq]
      exact ((hs p.2).complex_tail hv (a p.1) (Real.sqrt_nonneg _)).trans
        (radius_tail hn hδ h₁ (mul_nonneg hv (by positivity)))
    · rw [hcard, nsmul_eq_mul]
      by_cases hn : n = 0
      · simpa [hn] using hδ.le
      · rw [mul_div_cancel₀ _ (by exact_mod_cast hn : (n:ℝ) ≠ 0)]

end RSFBase.NoiseAnalysis

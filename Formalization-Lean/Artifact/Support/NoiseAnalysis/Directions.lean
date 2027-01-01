import Artifact.Support.NoiseAnalysis.PlaneProxy
import Artifact.Support.Analysis.AngularNet

/-! # One-sided directional tails with an arbitrary number of angles -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory ProbabilityTheory Real

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] {X : Ω → I → ℝ} {S : Matrix I I ℝ} {M : ℕ}

theorem subgaussian_upper {Y : Ω → ℝ} {v t : ℝ}
    (h : HasSubgaussianMGF Y v.toNNReal μ) (hv : 0 ≤ v) (ht : 0 < t) :
    μ.real {ω | t ≤ Y ω} ≤ gaussianTail 1 v t := by
  by_cases he : v = 0
  · refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
      ((subgaussian_abs_ge h hv ht).trans_eq ?_)
    · exact fun ω hw => (show t ≤ Y ω from hw).trans (le_abs_self _)
    · simp [gaussianTail, he]
  · simpa only [gaussianTail, ite_eq_right he, one_mul, Real.coe_toNNReal _ hv]
      using h.measure_ge_le ht.le

theorem one_tail_mono {v w : ℝ} (hv : 0 ≤ v) (hw : v ≤ w) (t : ℝ) :
    gaussianTail 1 v t ≤ gaussianTail 1 w t := by
  by_cases hz : v = 0
  · rw [gaussianTail, ite_eq_left hz]
    exact gaussianTail_nonneg zero_le_one _ _
  have hv' := hv.lt_of_ne (Ne.symm hz)
  have hw' := hv'.trans_le hw
  simp only [gaussianTail, ite_eq_right hz, ite_eq_right hw'.ne', one_mul, neg_div]
  exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity) (by linarith)))

def directionalSum (H : PlaneForm) (M : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin M, gaussianTail 1 (H.eval (cos (angleOf j)) (sin (angleOf j))) (t * cos (π/M))

theorem SubgaussianRows.directions (h : SubgaussianRows μ X S) (hs : S.PosSemidef)
    (a : I → ℂ) (hM : 3 ≤ M) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < ‖project a (X ω)‖} ≤ directionalSum (planeProxy a S) M t := by
  let f := fun j : Fin M => {ω | t * cos (π / M) ≤
    cos (angleOf j) * (project a (X ω)).re + sin (angleOf j) * (project a (X ω)).im}
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le Finset.univ f).trans ?_)
  · intro ω hω
    obtain ⟨j, hj⟩ := project_direction (show 0 < M by omega) (project a (X ω))
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ _,
      le_trans (mul_le_mul_of_nonneg_right (le_of_lt hω) (cos_mesh_pos hM).le) hj⟩
  · exact Finset.sum_le_sum fun j _ => subgaussian_upper
      (h.plane hs a (cos (angleOf j)) (sin (angleOf j))) (planeProxy_nonneg _ hs _ _)
        (mul_pos ht (cos_mesh_pos hM))

theorem directionalSum_le (a : I → ℂ) (hs : S.PosSemidef) (M : ℕ) (t : ℝ) :
    directionalSum (planeProxy a S) M t ≤
      M * gaussianTail 1 (planeProxy a S).largest (t * cos (π/M)) := by
  unfold directionalSum
  have he := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin M))
    (fun j => gaussianTail 1 ((planeProxy a S).eval (cos (angleOf j)) (sin (angleOf j)))
      (t * cos (π/M))) (gaussianTail 1 (planeProxy a S).largest (t * cos (π/M)))
    (fun j _ => one_tail_mono (planeProxy_nonneg _ hs _ _)
      ((planeProxy a S).eval_le (cos_sq_add_sin_sq (angleOf j))) _)
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using he

end RSFBase.NoiseAnalysis

import Artifact.Article.Noise.FreshLaw

/-! # Centering and simultaneous decoded error (U19) -/

noncomputable section
namespace RSF
open RSFBase.NoiseAnalysis MeasureTheory ProbabilityTheory Matrix
variable {Ω I K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] [DecidableEq I] {Y : Fin 3 → Ω → I → ℝ}

def coordinateProxy (E S : Matrix I I ℝ) (u v : ℝ) (i : I) : ℝ :=
  u * (∑ r, E i r ^ 2) + v * (1 + ∑ r, S i r ^ 2)

theorem center_coordinate (E S : Matrix I I ℝ) (i : I) (m L : ℝ) (hγ : 0 < L/2 - |m|)
    (h : iIndepFun Y μ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : ∀ j, IsotropicMGF μ (Y j) (![u,v,v] j)) :
    μ.real {ω | L/2 ≤ |m + ((E *ᵥ Y 0 ω) i + Y 1 ω i + (S *ᵥ Y 2 ω) i)|} ≤
      gaussianTail 2 (coordinateProxy E S u v i) (L/2 - |m|) := by
  let r : Fin 3 → I → ℝ := ![E i, (1 : Matrix I I ℝ) i, S i]
  have hpos (j : Fin 3) : 0 ≤ ![u,v,v] j := by fin_cases j <;> first | exact hu | exact hv
  have hm := independent_dot h hpos hs r
  have he : (∑ j, ![u,v,v] j * ∑ k, r j k ^ 2) = coordinateProxy E S u v i := by
    simp [r, Fin.sum_univ_succ, coordinateProxy, Matrix.one_apply, ite_pow]
    ring
  rw [he] at hm
  have hW : 0 ≤ coordinateProxy E S u v i := by unfold coordinateProxy; positivity
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (subgaussian_abs_ge hm hW hγ)
  intro ω hω
  have he' : (∑ j, r j ⬝ᵥ Y j ω) = (E *ᵥ Y 0 ω) i + Y 1 ω i + (S *ᵥ Y 2 ω) i := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change (E *ᵥ Y 0 ω) i + (((1 : Matrix I I ℝ) *ᵥ Y 1 ω) i + (S *ᵥ Y 2 ω) i) = _
    rw [Matrix.one_mulVec, add_assoc]
  simp only [Set.mem_ofPred_eq, he'] at hω ⊢
  exact sub_le_iff_le_add'.mpr (hω.trans (abs_add_le _ _))

theorem fresh_all_slots (D : Finset K) (E S : Matrix I I ℝ) (m : I → ℝ)
    (a : K → I → ℂ) (e s β : K → ℂ)
    {Δ t L : ℝ} (hΔ : 0 < Δ) (ht : ∀ k ∈ D, ‖β k‖ < t) (hγ : ∀ i, 0 < L/2 - |m i|)
    (h : iIndepFun Y μ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : ∀ j, IsotropicMGF μ (Y j) (![u,v,v] j)) :
    μ.real {ω | (∃ i, L/2 ≤ |m i + ((E *ᵥ Y 0 ω) i + Y 1 ω i + (S *ᵥ Y 2 ω) i)|) ∨
      ∃ k ∈ D, t < ‖β k + freshError (a k) (e k) (s k) Y ω / Δ‖} ≤
        (∑ i, gaussianTail 2 (coordinateProxy E S u v i) (L/2 - |m i|)) +
        ∑ k ∈ D, gaussianTail 4 (freshProxy (a k) (e k) (s k) u v) (Δ * (t - ‖β k‖)) := by
  let f := fun i => {ω | L/2 ≤ |m i + ((E *ᵥ Y 0 ω) i + Y 1 ω i + (S *ᵥ Y 2 ω) i)|}
  let g := fun k => {ω | t < ‖β k + freshError (a k) (e k) (s k) Y ω / Δ‖}
  refine (fail_two μ (a := ⋃ i ∈ Finset.univ, f i) (b := ⋃ k ∈ D, g k) ?_).trans
    (add_le_add ((measureReal_biUnion_finset_le Finset.univ f).trans ?_)
      ((measureReal_biUnion_finset_le D g).trans ?_))
  · rintro ω hf hg (⟨i, hi⟩ | ⟨k, hk, hw⟩)
    · exact hf (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hi⟩)
    · exact hg (Set.mem_iUnion₂.mpr ⟨k, hk, hw⟩)
  · exact Finset.sum_le_sum fun i _ => center_coordinate E S i (m i) L (hγ i) h hu hv hs
  · exact Finset.sum_le_sum fun k hk => fresh_tail (a k) (e k) (s k) (β k) hΔ (ht k hk) h hu hv hs

end RSF

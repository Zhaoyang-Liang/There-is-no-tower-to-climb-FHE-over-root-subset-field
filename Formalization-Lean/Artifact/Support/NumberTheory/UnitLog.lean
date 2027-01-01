import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! # Uniform approximation by logarithms of units -/

namespace RSFBase
open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- Rounding the coordinates in a Dirichlet lattice basis gives a uniform
error bound in the weighted logarithm space with one place omitted. -/
theorem exists_unit_log_lattice_bound :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ y : logSpace K, ∃ u : (𝓞 K)ˣ,
      ‖logEmbedding K (Additive.ofMul u) - y‖ ≤ r := by
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  refine ⟨∑ j, ‖b j‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun y => ?_⟩
  have hmem : (ZSpan.floor b y : logSpace K) ∈ unitLattice K := by
    have he : Submodule.span ℤ (Set.range b) = unitLattice K :=
      (basisUnitLattice K).ofZLatticeBasis_span ℝ (unitLattice K)
    exact he ▸ (ZSpan.floor b y).property
  obtain ⟨v, _, hv⟩ := Submodule.mem_map.mp hmem
  change logEmbedding K v = (ZSpan.floor b y : logSpace K) at hv
  refine ⟨v.toMul, ?_⟩
  change ‖logEmbedding K v - y‖ ≤ _
  rw [hv, norm_sub_rev, ← ZSpan.fract_apply]
  exact ZSpan.norm_fract_le b y

/-- A missing coordinate in a zero-sum vector is controlled by the others. -/
private theorem abs_le_of_sum_zero {ι : Type*} [Fintype ι] (i : ι) (f : ι → ℝ)
    (hf : ∑ j, f j = 0) {r : ℝ} (hr : 0 ≤ r) (hb : ∀ j, j ≠ i → |f j| ≤ r)
    (j : ι) : |f j| ≤ (Fintype.card ι : ℝ) * r := by
  by_cases h : j = i
  · subst j
    have he := (Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)).trans hf
    rw [eq_neg_of_add_eq_zero_right he, abs_neg, ← Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ r fun t ht => ?_).trans
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hr
    · rw [Real.norm_eq_abs]
      exact hb t (Finset.mem_erase.mp ht).1
  · exact (hb j h).trans (le_mul_of_one_le_left hr
      (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)))

/-- Approximation at every infinite place. The target has weighted sum zero,
where a complex place has weight two and a real place has weight one. -/
theorem exists_unit_log_approximation_places :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ y : InfinitePlace K → ℝ,
      (∑ w, (mult w : ℝ) * y w) = 0 → ∃ u : (𝓞 K)ˣ, ∀ w : InfinitePlace K,
        |Real.log (w (u.val : K)) - y w| ≤ ρ := by
  obtain ⟨r, hr, hr'⟩ := exists_unit_log_lattice_bound K
  refine ⟨(Fintype.card (InfinitePlace K) : ℝ) * r, mul_nonneg (Nat.cast_nonneg _) hr, ?_⟩
  intro y hy
  let z : logSpace K := fun w => (mult w.val : ℝ) * y w.val
  obtain ⟨u, hu⟩ := hr' z
  let f (w : InfinitePlace K) := (mult w : ℝ) * (Real.log (w (u.val : K)) - y w)
  have hf : ∑ w, f w = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, hy, sub_zero]
    exact sum_mult_mul_log u
  have hb (w : InfinitePlace K) (hw : w ≠ w₀) : |f w| ≤ r := by
    have ht := (norm_le_pi_norm (logEmbedding K (Additive.ofMul u) - z) ⟨w, hw⟩).trans hu
    rw [Real.norm_eq_abs, Pi.sub_apply, logEmbedding_component] at ht
    rw [show f w = _ from mul_sub (mult w : ℝ) (Real.log (w (u.val : K))) (y w)]
    exact ht
  refine ⟨u, fun w => ?_⟩
  have h := abs_le_of_sum_zero w₀ f hf hr hb w
  dsimp only [f] at h
  rw [abs_mul, Nat.abs_cast] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) one_le_mult).trans h

/-- A single radius, depending only on K, works simultaneously for all
conjugation-invariant targets on the zero-sum hyperplane of complex embeddings. -/
theorem exists_unit_log_approximation :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x : (K →+* ℂ) → ℝ,
      (∀ σ, x (Complex.conjAe.toRingEquiv.toRingHom.comp σ) = x σ) →
      (∑ σ, x σ) = 0 → ∃ u : (𝓞 K)ˣ, ∀ σ : K →+* ℂ,
        |Real.log ‖σ (u.val : K)‖ - x σ| ≤ ρ := by
  obtain ⟨ρ, hρ, h⟩ := exists_unit_log_approximation_places K
  refine ⟨ρ, hρ, ?_⟩
  intro x hc hx
  let y (w : InfinitePlace K) := x w.embedding
  have hy (σ : K →+* ℂ) : y (InfinitePlace.mk σ) = x σ := by
    unfold y
    rcases embedding_mk_eq σ with he | he
    · rw [he]
    · rw [he]
      exact hc σ
  have hs : ∑ w, (mult w : ℝ) * y w = 0 := by
    rw [← hx, ← Finset.sum_fiberwise _ (fun σ => InfinitePlace.mk σ)]
    refine Finset.sum_congr rfl fun w _ => ?_
    symm
    calc
      _ = ∑ _σ ∈ Finset.univ.filter (fun σ => InfinitePlace.mk σ = w), y w := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [← (Finset.mem_filter.mp hσ).2, hy]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_filter_mk_eq]
  obtain ⟨u, hu⟩ := h y hs
  refine ⟨u, fun σ => ?_⟩
  have he := hu (InfinitePlace.mk σ)
  rw [hy, InfinitePlace.apply] at he
  exact he

end RSFBase

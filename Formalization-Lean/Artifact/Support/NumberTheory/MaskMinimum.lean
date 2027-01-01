import Artifact.Support.NumberTheory.MaskBounds

/-! # Minimum leakage at any positive scale -/

noncomputable section
namespace RSFBase
open NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {A : Subalgebra ℤ K}
variable {D : Finset (K →+* ℂ)} {Δ ε : ℝ}

/-- Bound all embeddings of the sublevel set and minimize there. -/
theorem exists_minimal_mask (hfin : ∀ B : ℝ, {x : A | ∀ σ : K →+* ℂ, ‖σ x.val‖ ≤ B}.Finite)
    (hi : Dᶜ.Nonempty) (hΔ : 0 < Δ) {x : A} (hx : MaskFeasible D Δ ε x) :
    ∃ μ : A, MaskFeasible D Δ ε μ ∧
      ∀ a : A, MaskFeasible D Δ ε a → inactivePeak D hi Δ μ ≤ inactivePeak D hi Δ a := by
  let f : A → ℝ := inactivePeak D hi Δ
  let S := {a : A | MaskFeasible D Δ ε a ∧ f a ≤ f x}
  have hs : S.Finite := by
    refine (hfin (max (Δ * (1 + ε)) (Δ * f x))).subset ?_
    intro a ha σ
    by_cases hσ : σ ∈ D
    · exact (ha.1.active_norm_le hΔ σ hσ).trans (le_max_left _ _)
    · exact ((inactive_norm_le hi hΔ a σ (Finset.mem_compl.mpr hσ)).trans
        (mul_le_mul_of_nonneg_left ha.2 hΔ.le)).trans (le_max_right _ _)
  have hxS : x ∈ S := ⟨hx, le_rfl⟩
  obtain ⟨μ, hμ, hmin⟩ := Set.exists_min_image S f hs ⟨x, hxS⟩
  refine ⟨μ, hμ.1, fun a ha => ?_⟩
  rcases le_total (f a) (f x) with h | h
  · exact hmin a ⟨ha, h⟩
  · exact (hmin x hxS).trans h

/-- A minimizer exists for each Δ and the two positive constants
are independent of Δ. The inactive cardinality includes both conjugates. -/
theorem IsOrderIn.mask_minimum (hA : IsOrderIn A)
    (hfin : ∀ B : ℝ, {x : A | ∀ σ : K →+* ℂ, ‖σ x.val‖ ≤ B}.Finite)
    {B : ℝ} (hB : 0 < B) (hc : SlotCover A (fun _ => B))
    (hconj : ∀ σ, conjEmbedding σ ∈ D ↔ σ ∈ D) (hd : D.Nonempty)
    (hi : Dᶜ.Nonempty) (hε : 0 < ε) (he : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ Δ : ℝ, 0 < Δ →
      ∃ μ : A, MaskFeasible D Δ ε μ ∧
        (∀ a : A, MaskFeasible D Δ ε a → inactivePeak D hi Δ μ ≤ inactivePeak D hi Δ a) ∧
        c * maskRate (Fintype.card (K →+* ℂ)) Dᶜ.card Δ ≤ inactivePeak D hi Δ μ ∧
        inactivePeak D hi Δ μ ≤ C * maskRate (Fintype.card (K →+* ℂ)) Dᶜ.card Δ := by
  obtain ⟨C, hC, hu⟩ := hA.slotCover_upper hB hc
  let c := maskConstant D.card Dᶜ.card 1 (1+ε)
  refine ⟨c, max c (maskConstant D.card Dᶜ.card C ε),
    maskConstant_pos _ _ zero_lt_one (by positivity), le_max_left _ _, ?_⟩
  intro Δ hΔ
  obtain ⟨x, hx, hx'⟩ := mask_upper hC hu hconj hi hΔ hε
  obtain ⟨μ, hμ, hmin⟩ := exists_minimal_mask hfin hi hΔ hx
  exact ⟨μ, hμ, hmin, hA.mask_lower hd hi hΔ hε he hμ,
    (hmin x hx).trans (hx'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (maskRate_pos _ _ hΔ).le))⟩

end RSFBase

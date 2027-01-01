import Artifact.Support.RootSubsetFields.Fields

/-!
# Sums of roots

We work with equal-size subsets. A transposition exchanging one index in each
set difference changes their sums in opposite ways. In characteristic zero
the two changes cannot agree. No hypothesis on the size of the complement
is needed for this argument.
-/

noncomputable section
namespace RootSubsetFields

open IntermediateField Equiv
variable {ι F E : Type*} [Field F] [Field E] [Algebra F E]
variable {α : ι → E} (ρ : (E ≃ₐ[F] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[F] E) i, σ (α i) = α (ρ σ i))

include hact in
/-- An internal transposition moves a chosen root while fixing the coefficient field. -/
theorem selected_root_not_mem (hinj : Function.Injective α)
    (hfull : Function.Surjective ρ) (T : Finset ι) (ht : 1 < T.card)
    (i : ι) (hi : i ∈ T) : α i ∉ subsetField F α T := by
  classical
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne ht i
  obtain ⟨σ, hσ⟩ := hfull (Equiv.swap i j)
  have hf : σ ∈ (subsetField F α T).fixingSubgroup := by
    rw [fixingSubgroup_eq ρ hact hinj, rootStabilizer, Subgroup.mem_comap, hσ]
    exact Equiv.Perm.swap_mem_stabilizer hi hj
  intro h
  have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hf (α i) h
  rw [hact σ, hσ, Equiv.swap_apply_left] at he
  exact hji (hinj he)

include hact in
private theorem swap_change [DecidableEq ι] (T : Finset ι) {i j : ι}
    (hi : i ∈ T) (hj : j ∉ T) (σ : E ≃ₐ[F] E) (hσ : ρ σ = Equiv.swap i j) :
    σ (∑ x ∈ T, α x) - (∑ x ∈ T, α x) = α j - α i := by
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi]
  · rw [hact, hσ, Equiv.swap_apply_left]
  · intro x hx hxi
    have hxj : x ≠ j := by rintro rfl; exact hj hx
    rw [hact, hσ, Equiv.swap_apply_of_ne_of_ne hxi hxj, sub_self]

variable [CharZero E]

include hact in
/-- Distinct subsets of the same size have distinct sums. -/
theorem subset_eq_of_sum_eq (hinj : Function.Injective α)
    (hfull : Function.Surjective ρ) {T U : Finset ι} (hc : T.card = U.card)
    (hsum : (∑ i ∈ T, α i) = ∑ i ∈ U, α i) : T = U := by
  classical
  by_contra hne
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp
    (show ¬T ⊆ U from fun h => hne (Finset.eq_of_subset_of_card_le h hc.ge))
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp
    (show ¬U ⊆ T from fun h => hne (Finset.eq_of_subset_of_card_le h hc.le).symm)
  obtain ⟨σ, hσ⟩ := hfull (Equiv.swap i j)
  have hT := swap_change ρ hact T hi hj' σ hσ
  have hU := swap_change ρ hact U hj hi' σ (hσ.trans (Equiv.swap_comm i j))
  rw [hsum, hU, ← neg_sub (α j) (α i), neg_eq_self, sub_eq_zero] at hT
  exact hj' (hinj hT ▸ hi : j ∈ T)

include hact in
/-- The root sum alone generates the coefficient field. -/
theorem subsetField_eq_adjoin_sum [FiniteDimensional F E] [IsGalois F E]
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ) (T : Finset ι) :
    subsetField F α T = IntermediateField.adjoin F {∑ i ∈ T, α i} := by
  rw [subsetField_eq_fixedField ρ hact hinj, IsGalois.fixedField_eq_iff_fixingSubgroup_eq]
  ext σ
  rw [RSFBase.fixes_adjoin_iff, Set.forall_mem_singleton, mem_rootStabilizer_iff]
  have hm : σ (∑ i ∈ T, α i) = ∑ i ∈ T.map (ρ σ).toEmbedding, α i := by
    simp [map_sum, Finset.sum_map, hact]
  rw [hm]
  exact ⟨subset_eq_of_sum_eq ρ hact hinj hfull (Finset.card_map _), fun h => by rw [h]⟩

end RootSubsetFields

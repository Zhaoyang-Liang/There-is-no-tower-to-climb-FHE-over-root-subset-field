import Artifact.Support.RootSubsetFields.Fields

/-! # A single replacement of a root -/

namespace RSFBase

variable {ι : Type*} [DecidableEq ι] {T : Finset ι} {i j : ι}

/-- Among permutations preserving T, those preserving its neighbor are exactly
those fixing the removed and inserted indices separately. -/
theorem preserves_neighbor_iff (hi : i ∈ T) (hj : j ∉ T)
    (π : Equiv.Perm ι) (hT : T.map π.toEmbedding = T) :
    (insert j (T.erase i)).map π.toEmbedding = insert j (T.erase i) ↔
      π i = i ∧ π j = j := by
  constructor
  · intro hU
    have hmem (S : Finset ι) (hS : S.map π.toEmbedding = S) (x : ι) :
        π x ∈ S ↔ x ∈ S := by
      have hx := Finset.mem_map' π.toEmbedding (a := x) (s := S)
      rwa [hS] at hx
    have hi' := (hmem T hT i).mpr hi
    have hj' : π j ∉ T := fun h => hj ((hmem T hT j).mp h)
    constructor
    · by_contra hn
      have hm := (hmem _ hU i).mp
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn, hi'⟩))
      exact hj ((Finset.mem_insert.mp hm).resolve_right (Finset.notMem_erase _ _) ▸ hi)
    · have hm := (hmem _ hU j).mpr (Finset.mem_insert_self _ _)
      exact (Finset.mem_insert.mp hm).resolve_right fun h => hj' (Finset.mem_erase.mp h).2
  · rintro ⟨h₁, h₂⟩
    rw [Finset.map_insert, Finset.map_erase, hT, Equiv.toEmbedding_apply,
      Equiv.toEmbedding_apply, h₁, h₂]

theorem neighbor_card (hi : i ∈ T) (hj : j ∉ T) :
    (insert j (T.erase i)).card = T.card := by
  rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_erase.mp h).2),
    Finset.card_erase_of_mem hi, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)]

theorem sdiff_neighbor (hi : i ∈ T) (hj : j ∉ T) :
    T \ insert j (T.erase i) = {i} := by
  rw [Finset.sdiff_insert_of_notMem hj, Finset.sdiff_erase hi, Finset.sdiff_self]
  rfl

end RSFBase

namespace RootSubsetFields

open IntermediateField

variable {ι F E : Type*} [DecidableEq ι] [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    {α : ι → E} (ρ : (E ≃ₐ[F] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[F] E) i, σ (α i) = α (ρ σ i))

include hact in
/-- The compositum with a neighboring field is obtained by adjoining exactly
the two roots involved in the replacement. No fullness hypothesis is needed. -/
theorem sup_neighbor_eq_adjoin_pair (hinj : Function.Injective α)
    {T : Finset ι} {i j : ι} (hi : i ∈ T) (hj : j ∉ T) :
    subsetField F α T ⊔ subsetField F α (insert j (T.erase i)) =
      subsetField F α T ⊔ IntermediateField.adjoin F {α i, α j} := by
  suffices h : (subsetField F α T ⊔ subsetField F α (insert j (T.erase i))).fixingSubgroup =
      (subsetField F α T ⊔ IntermediateField.adjoin F {α i, α j}).fixingSubgroup by
    exact IsGalois.intermediateFieldEquivSubgroup.injective
      (congrArg OrderDual.toDual h)
  rw [fixingSubgroup_sup, fixingSubgroup_sup, fixingSubgroup_eq ρ hact hinj,
    fixingSubgroup_eq ρ hact hinj]
  ext σ
  rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_rootStabilizer_iff, mem_rootStabilizer_iff,
    RSFBase.fixes_adjoin_iff, Set.forall_mem_insert, Set.forall_mem_singleton,
    hact, hact, hinj.eq_iff, hinj.eq_iff]
  exact and_congr_right (fun h => RSFBase.preserves_neighbor_iff hi hj _ h)

end RootSubsetFields

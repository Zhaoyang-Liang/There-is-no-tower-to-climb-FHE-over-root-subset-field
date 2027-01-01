import Artifact.Support.RootSubsetFields.Fields
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Degree and embeddings indexed by subsets of the roots -/

noncomputable section
namespace RootSubsetFields

open Polynomial IntermediateField
open scoped Pointwise

variable {ι F E : Type*} [Field F] [Field E] [Algebra F E]
variable {α : ι → E} (ρ : (E ≃ₐ[F] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[F] E) i, σ (α i) = α (ρ σ i))

/-- The orbit of the reference subset under the actual permutation image. -/
def subsetOrbit (T : Finset ι) : Set (Set.powersetCard ι T.card) := by
  classical
  exact MulAction.orbit ρ.range (⟨T, rfl⟩ : Set.powersetCard ι T.card)

theorem subsetOrbit_nonempty (T : Finset ι) : (subsetOrbit ρ T).Nonempty := by
  classical
  unfold subsetOrbit
  exact ⟨⟨T, rfl⟩, MulAction.mem_orbit_self (⟨T, rfl⟩ : Set.powersetCard ι T.card)⟩

theorem subsetOrbit_full (hfull : Function.Surjective ρ) (T : Finset ι)
    (U : Set.powersetCard ι T.card) : U ∈ subsetOrbit ρ T := by
  classical
  let _ : MulAction.IsPretransitive (Equiv.Perm ι) (Set.powersetCard ι T.card) :=
    Set.powersetCard.isPretransitive
  obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq (Equiv.Perm ι)
    (⟨T, rfl⟩ : Set.powersetCard ι T.card) U
  exact MulAction.mem_orbit_iff.mpr ⟨⟨π, MonoidHom.mem_range.mpr (hfull π)⟩, hπ⟩

include hact in
/-- The orbit size is the degree, even without a full symmetric action. -/
theorem subsetField_degree_orbit [IsGalois F E] (hinj : Function.Injective α) (T : Finset ι) :
    Module.finrank F (subsetField F α T) = Nat.card (subsetOrbit ρ T) := by
  classical
  let S : Set.powersetCard ι T.card := ⟨T, rfl⟩
  have hs : rootStabilizer ρ T =
      (MulAction.stabilizer ρ.range S).comap ρ.rangeRestrict := by
    ext σ
    rw [mem_rootStabilizer_iff, Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
      Subgroup.smul_def, ← Subtype.coe_inj, Set.powersetCard.coe_smul,
      Finset.map_eq_image, Finset.smul_finset_def]
    rfl
  rw [IntermediateField.finrank_eq_fixingSubgroup_index E, fixingSubgroup_eq ρ hact hinj,
    hs, Subgroup.index_comap_of_surjective _ ρ.rangeRestrict_surjective,
    MulAction.index_stabilizer, Nat.card_coe_set_eq]
  rfl

include hact in
/-- The degree is the number of k-element subsets when the action is full. -/
theorem subsetField_degree [IsGalois F E] (hinj : Function.Injective α)
    (hfull : Function.Surjective ρ) (T : Finset ι) :
    Module.finrank F (subsetField F α T) = (Nat.card ι).choose T.card := by
  let e : subsetOrbit ρ T ≃ Set.powersetCard ι T.card :=
    Equiv.subtypeUnivEquiv (subsetOrbit_full ρ hfull T)
  rw [subsetField_degree_orbit ρ hact hinj, Nat.card_congr e, Set.powersetCard.card]

/-- Treat a coefficient as an element of the field that it generates together
with the other coefficients. -/
def coeffIn (F : Type*) [Field F] [Algebra F E] (α : ι → E)
    (T : Finset ι) (n : ℕ) : subsetField F α T :=
  ⟨(subsetPoly α T).coeff n, IntermediateField.subset_adjoin F _ ⟨n, rfl⟩⟩

variable {L : Type*} [Field L] [Algebra F L]

include hact in
private theorem embedding_exists (T : Finset ι) (j : E →ₐ[F] L)
    (U : subsetOrbit ρ T) :
    ∃ f : subsetField F α T →ₐ[F] L,
      (∀ n, f (coeffIn F α T n) = j ((subsetPoly α U.val.val).coeff n)) ∧
      f.fieldRange = (subsetField F α U.val.val).map j := by
  classical
  obtain ⟨π, hπ⟩ := MulAction.mem_orbit_iff.mp
    (show U.val ∈ MulAction.orbit ρ.range (⟨T, rfl⟩ : Set.powersetCard ι T.card) from U.property)
  obtain ⟨σ, hσ⟩ := ρ.rangeRestrict_surjective π
  have ht : T.map (ρ σ).toEmbedding = U.val.val := by
    have he : ρ σ = π.val := congrArg Subtype.val hσ
    rw [he, ← hπ, Subgroup.smul_def, Set.powersetCard.coe_smul, Finset.map_eq_image,
      Finset.smul_finset_def]
    rfl
  have hc (n : ℕ) : σ ((subsetPoly α T).coeff n) = (subsetPoly α U.val.val).coeff n := by
    have h := map_subsetPoly ρ hact T σ
    rw [ht] at h
    rw [← h, Polynomial.coeff_map]
    rfl
  refine ⟨j.comp (σ.toAlgHom.comp (subsetField F α T).val), ?_, ?_⟩
  · exact fun n => congrArg j (hc n)
  · rw [← AlgHom.map_fieldRange, IntermediateField.fieldRange_comp_val]
    congr 1
    rw [subsetField, IntermediateField.adjoin_map, ← Set.range_comp]
    exact congrArg (fun g : ℕ → E => IntermediateField.adjoin F (Set.range g)) (funext hc)

include hact in
/-- All embeddings are indexed by the orbit of the selected subset. -/
theorem embeddings_by_orbit [Finite ι] [FiniteDimensional F E] [IsGalois F E]
    (hinj : Function.Injective α) (T : Finset ι) (j : E →ₐ[F] L) :
    ∃ e : subsetOrbit ρ T ≃ (subsetField F α T →ₐ[F] L),
      ∀ U, (∀ n, e U (coeffIn F α T n) = j ((subsetPoly α U.val.val).coeff n)) ∧
        (e U).fieldRange = (subsetField F α U.val.val).map j := by
  classical
  choose f hf using embedding_exists ρ hact T j
  have inj : Function.Injective f := by
    intro U V h
    apply Subtype.ext
    apply Subtype.ext
    apply subsetPoly_injective hinj
    ext n
    apply j.injective
    exact ((hf U).1 n).symm.trans (by rw [h]; exact (hf V).1 n)
  have card : Nat.card (subsetOrbit ρ T) =
      Nat.card (subsetField F α T →ₐ[F] L) := by
    refine le_antisymm (Nat.card_le_card_of_injective f inj) ?_
    rw [← subsetField_degree_orbit ρ hact hinj T]
    exact card_algHom_le_finrank F (subsetField F α T) L
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj, card⟩), hf⟩

include hact in
/-- Every embedding is accounted for, including into an overfield such as ℂ.
The bijection specifies both the coefficient images and the image field. -/
theorem embeddings_by_subset [Finite ι] [FiniteDimensional F E] [IsGalois F E]
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
    (T : Finset ι) (j : E →ₐ[F] L) :
    ∃ e : Set.powersetCard ι T.card ≃ (subsetField F α T →ₐ[F] L),
      ∀ U, (∀ n, e U (coeffIn F α T n) = j ((subsetPoly α U.val).coeff n)) ∧
        (e U).fieldRange = (subsetField F α U.val).map j := by
  obtain ⟨e, he⟩ := embeddings_by_orbit ρ hact hinj T j
  let b : subsetOrbit ρ T ≃ Set.powersetCard ι T.card :=
    Equiv.subtypeUnivEquiv (subsetOrbit_full ρ hfull T)
  exact ⟨b.symm.trans e, fun U => he (b.symm U)⟩

end RootSubsetFields

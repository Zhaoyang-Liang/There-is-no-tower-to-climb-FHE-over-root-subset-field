import Artifact.Support.RootSubsetFields.Embeddings
import Mathlib.FieldTheory.Galois.Abelian

/-! # Rigidity for subsets strictly smaller than half the root set -/

noncomputable section
namespace RootSubsetFields
open IntermediateField
open scoped Pointwise

variable {ι F E : Type*} [Field F] [Field E] [Algebra F E]
variable {α : ι → E} (ρ : (E ≃ₐ[F] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[F] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
variable [Finite ι]
include hact hinj hfull

/-- A k-subset with 2k < m is determined by its coefficient field.
The strict inequality supplies a spare index outside both subsets. -/
theorem subset_eq_of_field_eq {T U : Finset ι} (hc : T.card = U.card)
    (hsmall : 2 * T.card < Nat.card ι)
    (heq : subsetField F α T = subsetField F α U) : T = U := by
  classical
  let _ := Fintype.ofFinite ι
  by_contra hne
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp
    (show ¬T ⊆ U from fun h => hne (Finset.eq_of_subset_of_card_le h hc.ge))
  have hlt : (T ∪ U).card < (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    have := Finset.card_union_le T U
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_union, not_or] at hj
  obtain ⟨σ, hσ⟩ := hfull (Equiv.swap i j)
  have hu : σ ∈ (subsetField F α U).fixingSubgroup := by
    rw [fixingSubgroup_eq ρ hact hinj, rootStabilizer, Subgroup.mem_comap, hσ,
      MulAction.mem_stabilizer_iff]
    have hs := Equiv.Perm.swap_mem_stabilizer (s := (U : Set ι)ᶜ)
      (a := i) (b := j) hi' hj.2
    rw [MulAction.mem_stabilizer_iff, Set.smul_set_compl] at hs
    exact compl_injective hs
  rw [← heq, fixingSubgroup_eq ρ hact hinj, mem_rootStabilizer_iff, hσ] at hu
  have hmem := (Finset.mem_map' (Equiv.swap i j).toEmbedding).mpr hi
  rw [hu] at hmem
  exact hj.1 (by simpa using hmem)

variable [FiniteDimensional F E] [IsGalois F E]

/-- Among all the embeddings, only inclusion has the original field as its image. -/
theorem embedding_eq_val (T : Finset ι) (hsmall : 2 * T.card < Nat.card ι)
    (f : subsetField F α T →ₐ[F] E) (hf : f.fieldRange = subsetField F α T) :
    f = (subsetField F α T).val := by
  obtain ⟨e, he⟩ := embeddings_by_subset ρ hact hinj hfull T (AlgHom.id F E)
  have identify (g : subsetField F α T →ₐ[F] E) (hg : g.fieldRange = subsetField F α T) :
      g = e ⟨T, rfl⟩ := by
    obtain ⟨U, rfl⟩ := e.surjective g
    rw [(he U).2, IntermediateField.map_id] at hg
    have hu : U.val = T :=
      subset_eq_of_field_eq ρ hact hinj hfull U.prop (by rw [U.prop]; exact hsmall) hg
    exact congrArg e (Subtype.ext hu)
  exact (identify f hf).trans (identify _ (IntermediateField.fieldRange_val _)).symm

theorem aut_subsingleton (T : Finset ι) (hsmall : 2 * T.card < Nat.card ι) :
    Subsingleton (subsetField F α T ≃ₐ[F] subsetField F α T) := by
  let K := subsetField F α T
  have h (σ : K ≃ₐ[F] K) : K.val.comp σ.toAlgHom = K.val := by
    apply embedding_eq_val ρ hact hinj hfull T hsmall
    rw [← AlgHom.map_fieldRange, σ.fieldRange_eq_top, ← AlgHom.fieldRange_eq_map,
        IntermediateField.fieldRange_val]
  constructor
  intro σ τ
  ext x
  exact DFunLike.congr_fun ((h σ).trans (h τ).symm) x

theorem not_galois (T : Finset ι) (hpos : 0 < T.card)
    (hsmall : 2 * T.card < Nat.card ι) : ¬ IsGalois F (subsetField F α T) := by
  intro hg
  have hne := (subsetField_isAtom ρ hact hinj hfull T hpos hsmall).ne_bot
  apply hne
  rw [← IntermediateField.finrank_eq_one_iff, ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_eq_one_iff_unique.mpr ⟨aut_subsingleton ρ hact hinj hfull T hsmall, ⟨1⟩⟩

/-- This rules out embeddings into every abelian Galois extension. -/
theorem no_abelian_embedding (T : Finset ι) (hpos : 0 < T.card)
    (hsmall : 2 * T.card < Nat.card ι)
    (L : Type*) [Field L] [Algebra F L] [IsAbelianGalois F L] :
    IsEmpty (subsetField F α T →ₐ[F] L) := by
  exact ⟨fun f => not_galois ρ hact hinj hfull T hpos hsmall
    (IsAbelianGalois.of_algHom f).toIsGalois⟩

end RootSubsetFields

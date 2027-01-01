import Artifact.Support.RootSubsetFields.Elementary
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! # Complex conjugation on embeddings of root-subset fields -/

noncomputable section
namespace RootSubsetFields

open NumberField
open scoped ComplexConjugate

variable {ι E : Type*} [Field E] [CharZero E]
    (α : ι → E) (j : E →ₐ[ℚ] ℂ) (c : Equiv.Perm ι)
    (hc : ∀ i, conj (j (α i)) = j (α (c i)))

include hc in
/-- Complex conjugation on the generating elementary symmetric functions. -/
theorem conj_subsetESymm (T : Finset ι) (n : ℕ) :
    conj (j (subsetESymm α T n)) = j (subsetESymm α (T.map c.toEmbedding) n) := by
  simp only [subsetESymm_eq_sum, Finset.powersetCard_map, Finset.sum_map, map_sum, map_prod]
  apply Finset.sum_congr rfl
  intro U _
  change (∏ i ∈ U, conj (j (α i))) = ∏ i ∈ U.map c.toEmbedding, j (α i)
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => hc i

include hc in
/-- The conjugate of a root-subset field is the field of the conjugate subset. -/
theorem map_conj_subsetField (T : Finset ι) :
    ((subsetField ℚ α T).map j).map (starRingEnd ℂ).toRatAlgHom =
      (subsetField ℚ α (T.map c.toEmbedding)).map j := by
  rw [IntermediateField.map_map, subsetField_eq_adjoin_esymm, subsetField_eq_adjoin_esymm,
    IntermediateField.adjoin_map, IntermediateField.adjoin_map, Set.image_image, Set.image_image,
    Finset.card_map]
  exact congrArg (fun f : ℕ → ℂ => IntermediateField.adjoin ℚ (f '' Set.Icc 1 T.card))
    (funext (conj_subsetESymm α j c hc T))

variable (T : Finset ι) (e : Set.powersetCard ι T.card ≃ (subsetField ℚ α T →ₐ[ℚ] ℂ))
    (he : ∀ U n, e U (subsetESymmIn ℚ α T n) = j (subsetESymm α U.val n))

include hc he in
/-- Complex conjugation on the embeddings is induced by the permutation on roots. -/
theorem conj_embedding (U : Set.powersetCard ι T.card) :
    (starRingEnd ℂ).toRatAlgHom.comp (e U) =
      e ⟨U.val.map c.toEmbedding, (Finset.card_map _).trans U.property⟩ := by
  apply IntermediateField.algHom_ext_of_eq_adjoin ℚ (subsetField_eq_adjoin_esymm ℚ α T)
  rintro _ ⟨n, _, rfl⟩
  let V : Set.powersetCard ι T.card :=
    ⟨U.val.map c.toEmbedding, (Finset.card_map _).trans U.property⟩
  change conj (e U (subsetESymmIn ℚ α T n)) = e V (subsetESymmIn ℚ α T n)
  rw [he, he]
  exact conj_subsetESymm α j c hc U.val n

include hc he in
theorem isReal_embedding_iff (U : Set.powersetCard ι T.card) :
    ComplexEmbedding.IsReal (e U).toRingHom ↔ U.val.map c.toEmbedding = U.val := by
  rw [ComplexEmbedding.isReal_iff]
  change ((starRingEnd ℂ).toRatAlgHom.comp (e U)).toRingHom = (e U).toRingHom ↔ _
  rw [conj_embedding α j c hc T e he]
  constructor
  · intro h
    have h₁ := e.injective (AlgHom.ext fun x => RingHom.congr_fun h x)
    exact congrArg Subtype.val h₁
  · exact fun h => congrArg (fun V => (e V).toRingHom) (Subtype.ext h)

/-- A real algebra embedding is equivalently a complex one fixed by conjugation. -/
def realEmbeddingsEquiv (K : Type*) [Field K] [CharZero K] :
    (K →ₐ[ℚ] ℝ) ≃ {f : K →ₐ[ℚ] ℂ // ComplexEmbedding.IsReal f.toRingHom} where
  toFun f := ⟨Complex.ofRealHom.toRatAlgHom.comp f, by
    apply ComplexEmbedding.isReal_iff.mpr
    exact RingHom.ext fun x => Complex.conj_ofReal (f x)⟩
  invFun f := f.property.embedding.toRatAlgHom
  left_inv f := AlgHom.ext fun _ => rfl
  right_inv f := Subtype.ext <| AlgHom.ext fun x => f.property.coe_embedding_apply x

include hc he in
/-- Restricting the subset indexing to conjugation-fixed subsets gives exactly the real embeddings. -/
def realEmbeddingsEquivFixed :
    (subsetField ℚ α T →ₐ[ℚ] ℝ) ≃
      {U : Set.powersetCard ι T.card // U.val.map c.toEmbedding = U.val} :=
  (realEmbeddingsEquiv _).trans
    (Equiv.subtypeEquiv e (fun U => (isReal_embedding_iff α j c hc T e he U).symm)).symm

include hc he in
theorem card_real_embeddings_eq_fixed :
    Nat.card (subsetField ℚ α T →ₐ[ℚ] ℝ) =
      Nat.card {U : Set.powersetCard ι T.card // U.val.map c.toEmbedding = U.val} :=
  Nat.card_congr (realEmbeddingsEquivFixed α j c hc T e he)

end RootSubsetFields

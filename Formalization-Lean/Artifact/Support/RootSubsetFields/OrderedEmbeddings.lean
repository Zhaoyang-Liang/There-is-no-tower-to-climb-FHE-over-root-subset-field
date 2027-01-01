import Artifact.Support.RootSubsetFields.Embeddings
import Mathlib.Order.Hom.PowersetCard

/-! # Simultaneous lifting of embeddings to prescribed tuples of roots -/

noncomputable section
namespace RootSubsetFields
open Set

variable {ι F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
variable {k m : ℕ}

/-- The lift to the ambient Galois field can match the chosen input tuple
pointwise with the increasing enumeration of a labelled subset. -/
theorem orderedEmbeddings [Finite ι] [FiniteDimensional F E] [IsGalois F E]
    {α : ι → E} (ρ : (E ≃ₐ[F] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[F] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
    (T : Finset ι) (t : Fin k ↪ ι) (ht : Finset.univ.map t = T)
    (g : Fin m ≃ ι) (j : E →ₐ[F] L) :
    ∃ e : powersetCard (Fin m) k ≃ (subsetField F α T →ₐ[F] L),
      ∀ U, ∃ f : E →ₐ[F] L, (∀ y, e U y = f y.val) ∧
        (∀ i, f (α (t i)) = j (α (g (powersetCard.ofFinEmbEquiv.symm U i)))) := by
  classical
  have hk : k = T.card := by rw [← ht, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  subst k
  obtain ⟨e, he⟩ := embeddings_by_subset ρ hact hinj hfull T j
  let b : powersetCard (Fin m) T.card ≃ powersetCard ι T.card :=
    Equiv.ofBijective (powersetCard.map T.card g.toEmbedding)
      ((Nat.bijective_iff_injective_and_card _).mpr ⟨
        fun _ _ h => Subtype.ext (Finset.map_injective g.toEmbedding (congrArg Subtype.val h)),
        by rw [powersetCard.card, powersetCard.card, Nat.card_congr g]⟩)
  refine ⟨b.trans e, fun U => ?_⟩
  let u := (powersetCard.ofFinEmbEquiv.symm U).toEmbedding.trans g.toEmbedding
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair t u t.injective u.injective
  obtain ⟨σ, rfl⟩ := hfull π
  have hU : T.map (ρ σ).toEmbedding = (b U).val := by
    have hu : Finset.univ.map (powersetCard.ofFinEmbEquiv.symm U).toEmbedding = U.val :=
      congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply U)
    change T.map (ρ σ).toEmbedding = U.val.map g.toEmbedding
    conv_lhs => rw [← ht, Finset.map_map]
    rw [← hu, Finset.map_map]
    exact congrArg (fun f : Fin T.card ↪ ι => Finset.univ.map f) (Function.Embedding.ext hπ)
  let f := j.comp σ.toAlgHom
  have hEq : e (b U) = f.comp (subsetField F α T).val := by
    apply IntermediateField.adjoin_algHom_ext F
    rintro _ ⟨n, rfl⟩
    change e (b U) (coeffIn F α T n) = j (σ ((subsetPoly α T).coeff n))
    rw [(he (b U)).1 n, ← hU, ← map_subsetPoly ρ hact, Polynomial.coeff_map]
    rfl
  refine ⟨f, fun y => DFunLike.congr_fun hEq y, fun i => ?_⟩
  change j (σ (α (t i))) = j (α (u i))
  rw [hact, hπ]

end RootSubsetFields

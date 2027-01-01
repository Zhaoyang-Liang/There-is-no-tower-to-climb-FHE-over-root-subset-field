import Artifact.Support.RootSubsetFields.Elementary

/-! # Complementary subsets and the automorphism at the middle level -/

noncomputable section
namespace RootSubsetFields

open IntermediateField
open scoped Pointwise

variable {ι F E : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Field E] [Algebra F E]
variable {α : ι → E} (ρ : (E ≃ₐ[F] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[F] E) i, σ (α i) = α (ρ σ i))

/-- Complementation leaves the setwise stabilizer unchanged. -/
theorem rootStabilizer_compl (T : Finset ι) :
    rootStabilizer ρ Tᶜ = rootStabilizer ρ T := by
  ext σ
  simp only [rootStabilizer, Finset.coe_compl, Subgroup.mem_comap,
    MulAction.mem_stabilizer_iff, Set.smul_set_compl, compl_inj_iff]

variable [FiniteDimensional F E] [IsGalois F E]

include hact in
/-- The two complementary subsets generate the same field in any compatible
finite Galois extension, regardless of their sizes. -/
theorem subsetField_compl (hinj : Function.Injective α) (T : Finset ι) :
    subsetField F α Tᶜ = subsetField F α T := by
  rw [subsetField_eq_fixedField ρ hact hinj, subsetField_eq_fixedField ρ hact hinj T,
    rootStabilizer_compl]

include hact in
/-- When both blocks have equal positive size, complementing the subset induces
a nonidentity automorphism carrying each elementary symmetric generator to
the corresponding generator for its complement. -/
theorem exists_complement_automorphism (hinj : Function.Injective α)
    (hfull : Function.Surjective ρ) (T : Finset ι) (hpos : 0 < T.card)
    (hhalf : 2 * T.card = Nat.card ι) :
    ∃ σ : subsetField F α T ≃ₐ[F] subsetField F α T,
      σ ≠ 1 ∧ ∀ j, (σ (subsetESymmIn F α T j) : E) = subsetESymm α Tᶜ j := by
  have hc : Tᶜ.card = T.card := by
    rw [Finset.card_compl, ← Nat.card_eq_fintype_card, ← hhalf]
    omega
  let U : Set.powersetCard ι T.card := ⟨Tᶜ, hc⟩
  obtain ⟨e, he⟩ := embeddings_by_subset ρ hact hinj hfull T (AlgHom.id F E)
  have hK : (e U).fieldRange = subsetField F α T := by
    rw [(he U).2, IntermediateField.map_id]
    exact subsetField_compl ρ hact hinj T
  let σ := (e U).equivFieldRange.trans (equivOfEq hK)
  refine ⟨σ, ?_, map_subsetESymmIn α T hc (e U) (AlgHom.id F E) (he U).1⟩
  intro h
  have hpoly : subsetPoly α T = subsetPoly α Tᶜ := by
    ext n
    have hfix := congrArg (fun τ : subsetField F α T ≃ₐ[F] subsetField F α T =>
      (τ (coeffIn F α T n) : E)) h
    exact hfix.symm.trans ((he U).1 n)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact (Finset.notMem_compl.mpr hi) (by rw [← subsetPoly_injective hinj hpoly]; exact hi)

end RootSubsetFields

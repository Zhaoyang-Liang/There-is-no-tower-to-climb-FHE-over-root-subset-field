import Artifact.Support.RootSubsetFields.BaseChange

/-! # Normal extensions containing a root-subset field -/

noncomputable section

open IntermediateField
open scoped Pointwise

namespace RSFBase

variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]

/-- Automorphisms of a subfield over F preserve its intersection with any
normal extension of F in the same overfield. -/
theorem mem_normal_of_restrict {F M : IntermediateField k E} (hFM : F ≤ M)
    (L : IntermediateField F E) [hn : Normal F L]
    (σ : Gal(M/↥(IntermediateField.restrict hFM))) (x : M) (hx : (x : E) ∈ L) :
    (σ x : E) ∈ L := by
  let M' := IntermediateField.extendScalars hFM
  let φ : M' →ₐ[F] E :=
    { M'.val.toRingHom.comp σ.toRingEquiv.toRingHom with
      commutes' := fun r =>
        congrArg M.val (σ.commutes (IntermediateField.restrictAlgEquiv hFM r)) }
  let y : L := ⟨x, hx⟩
  have hm : minpoly F (σ x : E) = minpoly F y := by
    exact (minpoly.algHom_eq φ φ.injective x).trans
      ((IntermediateField.minpoly_eq (S := M') x).trans (IntermediateField.minpoly_eq y).symm)
  have hint : IsIntegral F (σ x : E) := by
    refine ⟨minpoly F (σ x : E), ?_, minpoly.aeval _ _⟩
    rw [hm]
    exact minpoly.monic (hn.isIntegral y)
  apply hint.mem_intermediateField_of_minpoly_splits
  rw [hm]
  exact hn.splits y

/-- The intersection with a normal extension of F is stable under the
Galois group fixing the common part of K and F. -/
theorem comap_mem_of_normal [FiniteDimensional k K] [IsGalois k K]
    (j : K →ₐ[k] E) (F : IntermediateField k E) [FiniteDimensional k F]
    (L : IntermediateField F E) [Normal F L] (σ : Gal(K/k))
    (hσ : σ ∈ (F.comap j).fixingSubgroup) (x : K) (hx : j x ∈ L) : j (σ x) ∈ L := by
  have := isGalois_compositumBase j F
  have := finiteDimensional_compositumBase j F
  rw [← compositumBase_comap j F, ← restrictionVia_range] at hσ
  obtain ⟨τ, rfl⟩ := hσ
  change (compositumEmbedding j F _ : E) ∈ L
  rw [restrictionVia_apply]
  exact mem_normal_of_restrict le_sup_right L τ (compositumEmbedding j F x) hx

end RSFBase

namespace RootSubsetFields

open RSFBase

variable {ι k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [FiniteDimensional k K] [IsGalois k K] [Fintype ι] [DecidableEq ι]
    {α : ι → K} (ρ : Gal(K/k) →* Equiv.Perm ι)
    (hact : ∀ (σ : Gal(K/k)) i, σ (α i) = α (ρ σ i))

include hact in
/-- A normal extension containing one nonempty proper subset field contains
the whole splitting field whenever the relative image contains the alternating group. -/
theorem fieldRange_le_of_normal (hinj : Function.Injective α) (hfaithful : Function.Injective ρ)
    (j : K →ₐ[k] E) (F : IntermediateField k E) [FiniteDimensional k F]
    (L : IntermediateField F E) [Normal F L] (T : Finset ι)
    (hpos : 1 ≤ T.card) (hlt : T.card < Nat.card ι) (h3 : 3 ≤ Nat.card ι)
    (hA : alternatingGroup ι ≤ baseGroup ρ j F)
    (hsub : (subsetField k α T).map j ≤ L.restrictScalars k) :
    j.fieldRange ≤ L.restrictScalars k := by
  let D := (L.restrictScalars k).comap j
  let S : Set.powersetCard ι T.card := ⟨T, rfl⟩
  have hfaith : FaithfulSMul (Equiv.Perm ι) (Set.powersetCard ι T.card) :=
    Set.powersetCard.faithfulSMul hpos (by rwa [ENat.card_eq_coe_natCard, ENat.natCast_lt_natCast])
  have htrans : MulAction.IsPretransitive (alternatingGroup ι) (Set.powersetCard ι T.card) :=
    Set.powersetCard.isPretransitive_alternatingGroup h3
  have hbot : D.fixingSubgroup = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    apply hfaithful
    rw [map_one]
    apply FaithfulSMul.eq_of_smul_eq_smul (α := Set.powersetCard ι T.card)
    intro U
    rw [one_smul]
    obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq (alternatingGroup ι) S U
    obtain ⟨σ, hσ, hρ⟩ := hA π.property
    have hu : ρ σ • S = U := by rw [hρ]; exact hπ
    have hfix : σ⁻¹ * τ * σ ∈ (subsetField k α T).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hxL : j x ∈ L := hsub (show j x ∈ (subsetField k α T).map j from ⟨x, hx, rfl⟩)
      have hσx : σ x ∈ D := comap_mem_of_normal j F L σ hσ x hxL
      change σ.symm (τ (σ x)) = x
      rw [hτ _ hσx, σ.symm_apply_apply]
    rw [fixingSubgroup_eq ρ hact hinj, rootStabilizer, Subgroup.mem_comap,
      MulAction.mem_stabilizer_iff] at hfix
    have hs : ρ (σ⁻¹ * τ * σ) • S = S := by
      rw [← Subtype.coe_inj, Set.powersetCard.coe_smul, ← Finset.coe_injective.eq_iff,
        Finset.coe_smul_finset]
      exact hfix
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff, hu] at hs
    exact hs
  have htop : D = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup D, hbot, IntermediateField.fixedField_bot]
  rw [AlgHom.fieldRange_eq_map, IntermediateField.map_le_iff_le_comap]
  exact htop.ge

end RootSubsetFields

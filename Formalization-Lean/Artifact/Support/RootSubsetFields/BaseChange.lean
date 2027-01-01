import Artifact.Support.RootSubsetFields.Compositum

/-! # Degrees and permutation orbits after finite base change -/

noncomputable section

open IntermediateField
open scoped Pointwise

namespace RSFBase

variable {ι k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]

/-- Restriction of the automorphisms over F to the normal field K via its embedding j. -/
def restrictionVia [Normal k K] (j : K →ₐ[k] E) (F : IntermediateField k E) :
    Gal(E/F) →* Gal(K/k) :=
  let : Algebra K E := j.toRingHom.toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  IntermediateField.restrictRestrictAlgEquivMapHom k K F E

theorem restrictionVia_apply [Normal k K] (j : K →ₐ[k] E) (F : IntermediateField k E)
    (σ : Gal(E/F)) (x : K) : j (restrictionVia j F σ x) = σ (j x) := by
  let : Algebra K E := j.toRingHom.toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  exact AlgEquiv.restrictNormal_commutes (MulSemiringAction.toAlgAut Gal(E/F) k E σ) K x

variable [FiniteDimensional k K] [IsGalois k K]

/-- The image of restriction is the pointwise stabilizer of the intersection with F. -/
theorem restrictionVia_range (j : K →ₐ[k] E) (F : IntermediateField k E)
    [FiniteDimensional F E] [IsGalois F E] :
    (restrictionVia j F).range = (F.comap j).fixingSubgroup := by
  rw [← IntermediateField.fixingSubgroup_fixedField (restrictionVia j F).range]
  congr 1
  ext x
  rw [mem_fixedField_iff]
  change _ ↔ j x ∈ F
  constructor
  · intro h
    obtain ⟨y, hy⟩ : j x ∈ Set.range (algebraMap F E) :=
      (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => by
        rw [← restrictionVia_apply j F, h _ ⟨σ, rfl⟩]
    rw [← hy]
    exact y.property
  · rintro hx _ ⟨σ, rfl⟩
    exact j.injective ((restrictionVia_apply j F σ x).trans (σ.commutes ⟨j x, hx⟩))

theorem compositumDegree_eq_relIndex_of_galois (j : K →ₐ[k] E) (F : IntermediateField k E)
    [FiniteDimensional k F] [FiniteDimensional F E] [IsGalois F E]
    (L : IntermediateField k K) :
    compositumDegree F (L.map j) = L.fixingSubgroup.relIndex (F.comap j).fixingSubgroup := by
  let M := IntermediateField.adjoin F ((L.map j) : Set E)
  have h : M.restrictScalars k = F ⊔ L.map j := by
    unfold M
    rw [restrictScalars_adjoin_eq_sup]
    exact congrArg (F ⊔ ·) (le_antisymm (adjoin_le_iff.mpr fun _ hx => hx) (subset_adjoin k _))
  have hd : compositumDegree F (L.map j) = Module.finrank F M := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := F))
    rw [finrank_mul_compositumDegree, ← h]
    exact (Module.finrank_mul_finrank k F M).symm
  have hfix : M.fixingSubgroup = L.fixingSubgroup.comap (restrictionVia j F) := by
    ext σ
    unfold M
    rw [fixes_adjoin_iff, Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hs x hx
      exact j.injective ((restrictionVia_apply j F σ x).trans (hs _ ⟨x, hx, rfl⟩))
    · rintro hs _ ⟨x, hx, rfl⟩
      exact (restrictionVia_apply j F σ x).symm.trans (congrArg j (hs x hx))
  rw [hd, IntermediateField.finrank_eq_fixingSubgroup_index E, hfix,
    Subgroup.index_comap, restrictionVia_range]

section BaseChange

variable (j : K →ₐ[k] E) (F : IntermediateField k E)

/-- F, viewed as an intermediate field of the compositum j(K)F. -/
abbrev compositumBase : IntermediateField k ↥(j.fieldRange ⊔ F) :=
  IntermediateField.restrict (show F ≤ j.fieldRange ⊔ F from le_sup_right)

/-- The canonical embedding of K into the compositum j(K)F. -/
def compositumEmbedding : K →ₐ[k] ↥(j.fieldRange ⊔ F) :=
  j.codRestrict (j.fieldRange ⊔ F).toSubalgebra (fun x =>
    (le_sup_left : j.fieldRange ≤ j.fieldRange ⊔ F) (show j x ∈ j.fieldRange from ⟨x, rfl⟩))

omit [FiniteDimensional k K] [IsGalois k K] in
theorem compositumBase_comap :
    (compositumBase j F).comap (compositumEmbedding j F) = F.comap j := by
  ext x
  exact mem_restrict le_sup_right (compositumEmbedding j F x)

/-- Galois extensions remain Galois after adjoining a base field. -/
theorem isGalois_compositumBase [FiniteDimensional k F] :
    IsGalois (compositumBase j F) ↥(j.fieldRange ⊔ F) := by
  have hK : j.fieldRange ≤ j.fieldRange ⊔ F := le_sup_left
  let K' := IntermediateField.restrict hK
  have : FiniteDimensional k j.fieldRange := j.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois k j.fieldRange := IsGalois.of_algEquiv j.equivFieldRange
  have : IsGalois k K' := IsGalois.of_algEquiv (restrictAlgEquiv hK)
  apply IsGalois.sup_right K'
  rw [← lift_inj, lift_top, lift_sup, lift_restrict, lift_restrict]

omit [IsGalois k K] in
theorem finiteDimensional_compositumBase [FiniteDimensional k F] :
    FiniteDimensional (compositumBase j F) ↥(j.fieldRange ⊔ F) := by
  have : FiniteDimensional k j.fieldRange := j.equivFieldRange.toLinearEquiv.finiteDimensional
  exact FiniteDimensional.right k (compositumBase j F) ↥(j.fieldRange ⊔ F)

/-- Compute [FL : F] in any common overfield, assuming only K/k Galois
and F/k finite. The subgroup on the right fixes the intersection K ∩ F. -/
theorem compositumDegree_eq_relIndex_of_embedding [FiniteDimensional k F]
    (L : IntermediateField k K) :
    compositumDegree F (L.map j) = L.fixingSubgroup.relIndex (F.comap j).fixingSubgroup := by
  let M := j.fieldRange ⊔ F
  let F' := compositumBase j F
  let j' := compositumEmbedding j F
  have : IsGalois F' M := isGalois_compositumBase j F
  have : FiniteDimensional F' M := finiteDimensional_compositumBase j F
  have : FiniteDimensional k F' :=
    (restrictAlgEquiv (show F ≤ M from le_sup_right)).toLinearEquiv.finiteDimensional
  have heq := compositumDegree_eq_relIndex_of_galois j' F' L
  have e : F'.map M.val = F := lift_restrict le_sup_right
  have hcomp : M.val.comp j' = j := by ext; rfl
  rw [← compositumDegree_map F' (L.map j') M.val, map_map, e, hcomp, compositumBase_comap] at heq
  exact heq

end BaseChange
end RSFBase

namespace RootSubsetFields

open RSFBase

variable {ι k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    {α : ι → K} (ρ : Gal(K/k) →* Equiv.Perm ι)
    (hact : ∀ (σ : Gal(K/k)) i, σ (α i) = α (ρ σ i))

/-- Image of the stabilizer of the intersection K ∩ F acting on the root labels. -/
def baseGroup (j : K →ₐ[k] E) (F : IntermediateField k E) : Subgroup (Equiv.Perm ι) :=
  (F.comap j).fixingSubgroup.map ρ

/-- The permutation action of Gal(j(K)F/F), via restriction to j(K). -/
def relativeAction [Normal k K] (j : K →ₐ[k] E) (F : IntermediateField k E) :
    Gal(↥(j.fieldRange ⊔ F)/↥(compositumBase j F)) →* Equiv.Perm ι :=
  ρ.comp (restrictionVia (compositumEmbedding j F) (compositumBase j F))

include hact in
theorem relativeAction_apply [Normal k K] (j : K →ₐ[k] E) (F : IntermediateField k E)
    (σ : Gal(↥(j.fieldRange ⊔ F)/↥(compositumBase j F))) (i : ι) :
    σ (compositumEmbedding j F (α i)) =
      compositumEmbedding j F (α (relativeAction ρ j F σ i)) := by
  rw [← restrictionVia_apply (compositumEmbedding j F) (compositumBase j F), hact]
  rfl

variable [FiniteDimensional k K] [IsGalois k K]

/-- The intersection description agrees with the image of the relative Galois action. -/
theorem relativeAction_range (j : K →ₐ[k] E) (F : IntermediateField k E)
    [FiniteDimensional k F] :
    (relativeAction ρ j F).range = baseGroup ρ j F := by
  have := isGalois_compositumBase j F
  have := finiteDimensional_compositumBase j F
  rw [relativeAction, MonoidHom.range_comp, restrictionVia_range, compositumBase_comap]
  rfl

include hact in
/-- The degree of a root-subset field after base change is the size of the orbit
of the defining subset under the image over the new base. -/
theorem baseChange_degree_eq_orbit [DecidableEq ι] (hinj : Function.Injective α)
    (j : K →ₐ[k] E) (F : IntermediateField k E) [FiniteDimensional k F] (T : Finset ι) :
    compositumDegree F ((subsetField k α T).map j) =
      (MulAction.orbit (baseGroup ρ j F) (⟨T, rfl⟩ : Set.powersetCard ι T.card)).ncard := by
  let H := (F.comap j).fixingSubgroup.map ρ
  let S : Set.powersetCard ι T.card := ⟨T, rfl⟩
  have hs : (MulAction.stabilizer (Equiv.Perm ι) (T : Set ι)).subgroupOf H =
      MulAction.stabilizer H S := by
    ext σ
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
      Subgroup.smul_def, ← Subtype.coe_inj, Set.powersetCard.coe_smul,
      ← Finset.coe_injective.eq_iff, Finset.coe_smul_finset]
  rw [compositumDegree_eq_relIndex_of_embedding, fixingSubgroup_eq ρ hact hinj,
    rootStabilizer, Subgroup.relIndex_comap, Subgroup.relIndex, hs, MulAction.index_stabilizer]
  rfl

include hact in
/-- Containing the alternating group suffices for full degree on subsets. -/
theorem baseChange_degree_of_alternating [Fintype ι] [DecidableEq ι]
    (hinj : Function.Injective α) (j : K →ₐ[k] E) (F : IntermediateField k E)
    [FiniteDimensional k F] (T : Finset ι) (h3 : 3 ≤ Nat.card ι)
    (hA : alternatingGroup ι ≤ baseGroup ρ j F) :
    compositumDegree F ((subsetField k α T).map j) = (Nat.card ι).choose T.card := by
  let S : Set.powersetCard ι T.card := ⟨T, rfl⟩
  have horb : MulAction.orbit (baseGroup ρ j F) S = Set.univ := by
    let _ : MulAction.IsPretransitive (alternatingGroup ι) (Set.powersetCard ι T.card) :=
      Set.powersetCard.isPretransitive_alternatingGroup h3
    apply Set.eq_univ_of_forall
    intro U
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (alternatingGroup ι) S U
    exact MulAction.mem_orbit_iff.mpr ⟨⟨σ.val, hA σ.property⟩, hσ⟩
  rw [baseChange_degree_eq_orbit ρ hact hinj, horb, Set.ncard_univ, Set.powersetCard.card]

end RootSubsetFields

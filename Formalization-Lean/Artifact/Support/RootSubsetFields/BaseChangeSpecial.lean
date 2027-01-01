import Artifact.Support.RootSubsetFields.BaseChange
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Root-subset fields over abelian and totally real bases -/

noncomputable section

open IntermediateField
open scoped ComplexConjugate

namespace RootSubsetFields

variable {ι k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [Fintype ι] [DecidableEq ι]

/-- The common subfield, viewed inside the new base via j. -/
def comapToBase (j : K →ₐ[k] E) (F : IntermediateField k E) : F.comap j →ₐ[k] F :=
  (j.comp (F.comap j).val).codRestrict F.toSubalgebra (fun x => x.property)

open scoped IsMulCommutative in
/-- Over an abelian extension, the intersection is abelian. The commutator
of the original Galois group therefore acts over the new base. -/
theorem alternating_le_baseGroup_of_abelian (ρ : Gal(K/k) →* Equiv.Perm ι)
    (hfull : Function.Surjective ρ) (j : K →ₐ[k] E) (F : IntermediateField k E)
    [IsAbelianGalois k F] (h5 : 5 ≤ Nat.card ι) :
    alternatingGroup ι ≤ baseGroup ρ j F := by
  have : IsAbelianGalois k (F.comap j) := IsAbelianGalois.of_algHom (comapToBase j F)
  have h : commutator Gal(K/k) ≤ (F.comap j).fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker]
    exact Abelianization.commutator_subset_ker _
  have hmap := Subgroup.map_mono (f := ρ) h
  rw [commutator, Subgroup.map_commutator, Subgroup.map_top_of_surjective ρ hfull] at hmap
  rw [← alternatingGroup.commutator_perm_eq h5]
  exact hmap

/-- Total reality descends through the embedding of the common subfield. -/
theorem isTotallyReal_comap (j : K →ₐ[k] E) (F : IntermediateField k E)
    [FiniteDimensional k F] [NumberField.IsTotallyReal F] :
    NumberField.IsTotallyReal (F.comap j) := by
  let i := comapToBase j F
  let : Algebra (F.comap j) F := i.toRingHom.toAlgebra
  have : IsScalarTower k (F.comap j) F := IsScalarTower.of_algebraMap_eq fun r => (i.commutes r).symm
  have : Algebra.IsAlgebraic (F.comap j) F := Algebra.IsAlgebraic.tower_top (K := k) (F.comap j)
  exact NumberField.IsTotallyReal.of_algebra (F.comap j) F

section TotallyReal

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- Complex conjugation fixes every conjugate of a totally real subfield. -/
theorem conjugation_mem_normalCore (j : L →ₐ[ℚ] ℂ) (D : IntermediateField ℚ L)
    [NumberField.IsTotallyReal D] (c : Gal(L/ℚ)) (hc : ∀ x, j (c x) = conj (j x)) :
    c ∈ D.fixingSubgroup.normalCore := by
  intro σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let φ : D →+* ℂ := (j.toRingHom.comp σ.symm.toRingEquiv.toRingHom).comp D.toSubfield.subtype
  have hφ := NumberField.ComplexEmbedding.isReal_iff.mp
    (NumberField.IsTotallyReal.complexEmbedding_isReal φ)
  have heq : c (σ.symm x) = σ.symm x := by
    apply j.injective
    exact (hc _).trans (DFunLike.congr_fun hφ ⟨x, hx⟩)
  change σ (c (σ.symm x)) = x
  rw [heq, σ.apply_symm_apply]

/-- If complex conjugation moves a root, every totally real finite base
preserves at least the alternating group in a full symmetric action. -/
theorem alternating_le_baseGroup_of_totallyReal [Normal ℚ L] {α : ι → L}
    (ρ : Gal(L/ℚ) →* Equiv.Perm ι)
    (hact : ∀ (σ : Gal(L/ℚ)) i, σ (α i) = α (ρ σ i))
    (hfull : Function.Surjective ρ) (j : L →ₐ[ℚ] ℂ) (F : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F] [NumberField.IsTotallyReal F] (h5 : 5 ≤ Nat.card ι)
    (hmove : ∃ i, conj (j (α i)) ≠ j (α i)) :
    alternatingGroup ι ≤ baseGroup ρ j F := by
  let D := F.comap j
  have : NumberField.IsTotallyReal D := isTotallyReal_comap j F
  let : Algebra L ℂ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  let c := (Complex.conjAe.restrictScalars ℚ).restrictNormal L
  have hc (x : L) : j (c x) = conj (j x) :=
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) L x
  have hne : ρ c ≠ 1 := by
    obtain ⟨i, hi⟩ := hmove
    intro he
    apply hi
    rw [← hc, hact, he]
    rfl
  have hcD := conjugation_mem_normalCore j D c hc
  let N := D.fixingSubgroup.normalCore.map ρ
  have : N.Normal := (Subgroup.normalCore_normal _).map ρ hfull
  have hN : Nontrivial N :=
    (Subgroup.nontrivial_iff_exists_ne_one N).mpr ⟨ρ c, ⟨c, hcD, rfl⟩, hne⟩
  exact (Equiv.Perm.alternatingGroup_le_of_normal h5 hN).trans
    (Subgroup.map_mono D.fixingSubgroup.normalCore_le)

end TotallyReal
end RootSubsetFields

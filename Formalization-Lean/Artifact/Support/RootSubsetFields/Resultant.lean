import Artifact.Support.Polynomial.CrossProduct
import Artifact.Support.RootSubsetFields.Factors
import Artifact.Support.RootSubsetFields.OrderedEmbeddings
import Mathlib.RingTheory.Norm.Transitivity

/-! # The resultant of complementary factors in the coefficient order -/

noncomputable section
namespace RootSubsetFields
open Polynomial RSFBase

variable {ι E : Type*} [Field E]

section Products

variable [Fintype ι] [DecidableEq ι]

/-- Evaluating the complementary factor at each selected root gives the
corresponding product of differences, with the selected root first. -/
theorem resultant_subsetPoly_compl (α : ι → E) (T : Finset ι) :
    (subsetPoly α T).resultant (subsetPoly α Tᶜ) = crossProduct α T := by
  unfold subsetPoly crossProduct
  rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
  simp only [eval_prod, eval_sub, eval_X, eval_C]

/-- Equality of the full polynomial and the selected factor forces equality
of the complementary factor, hence equality of the cross products. -/
theorem crossProduct_eq_of_subsetPoly_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α : ι → E} {β : κ → E} {T : Finset ι} {U : Finset κ}
    (hs : subsetPoly α T = subsetPoly β U)
    (hall : subsetPoly α Finset.univ = subsetPoly β Finset.univ) :
    crossProduct α T = crossProduct β U := by
  have hc : subsetPoly α Tᶜ = subsetPoly β Uᶜ := by
    apply mul_left_cancel₀ (subsetPoly_monic α T).ne_zero
    rw [show subsetPoly α T * subsetPoly α Tᶜ = subsetPoly α Finset.univ from
      Finset.prod_mul_prod_compl T _, hs, hall]
    exact (Finset.prod_mul_prod_compl U (fun i => X - C (β i))).symm
  rw [← resultant_subsetPoly_compl, ← resultant_subsetPoly_compl, hs, hc]

end Products

variable [CharZero E] (α : ι → E) (T : Finset ι)

/-- The resultant of the chosen monic factor and the quotient by it, computed
entirely in the coefficient ring. The quotient is exact when f splits as stated
in `subsetResultant_spec`. -/
def subsetResultant (f : ℤ[X]) : coefficientRing α T :=
  let g := (exists_subsetPoly_lift α T).choose
  g.resultant (f.map (algebraMap ℤ (coefficientRing α T)) /ₘ g)

/-- The definition agrees with the resultant for any lift of the selected
factor to the coefficient ring. -/
theorem subsetResultant_eq_resultant (f : ℤ[X]) (g : (coefficientRing α T)[X])
    (hg : g.map (algebraMap (coefficientRing α T) E) = subsetPoly α T) :
    subsetResultant α T f =
      g.resultant (f.map (algebraMap ℤ (coefficientRing α T)) /ₘ g) := by
  have hi : Function.Injective (algebraMap (coefficientRing α T) E) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  have he : (exists_subsetPoly_lift α T).choose = g :=
    Polynomial.map_injective _ hi ((exists_subsetPoly_lift α T).choose_spec.1.trans hg.symm)
  subst g
  rfl

variable [Fintype ι] [DecidableEq ι] {f : ℤ[X]}
    (hf : f.map (algebraMap ℤ E) = subsetPoly α Finset.univ)

include hf

/-- Both factors are monic over the coefficient ring, with the complementary
factor obtained by exact monic division. -/
theorem subsetResultant_spec :
    let R := coefficientRing α T
    ∃ g h : R[X], g.map (algebraMap R E) = subsetPoly α T ∧
      h.map (algebraMap R E) = subsetPoly α Tᶜ ∧
      g.Monic ∧ h.Monic ∧ g.natDegree = T.card ∧ h.natDegree = Nat.card ι - T.card ∧
      h = f.map (algebraMap ℤ R) /ₘ g ∧ g * h = f.map (algebraMap ℤ R) ∧
      subsetResultant α T f = g.resultant h := by
  obtain ⟨g, h, hg, hh, hmg, hmh, hdg, hdh, hq, hp⟩ := exists_subsetPoly_factors α T hf
  refine ⟨g, h, hg, hh, hmg, hmh, hdg, hdh, hq, hp, ?_⟩
  rw [hq]
  exact subsetResultant_eq_resultant α T f g hg

/-- Under the inclusion in the splitting field the resultant is the product
of the differences across the two blocks. -/
theorem coe_subsetResultant :
    ((subsetResultant α T f).val : E) = crossProduct α T := by
  let R := coefficientRing α T
  obtain ⟨g, h, hg, hh, _, _, _, _, _, _, hr⟩ := subsetResultant_spec α T hf
  have hi : Function.Injective (algebraMap R E) := fun _ _ h => Subtype.ext (Subtype.ext h)
  change algebraMap R E (subsetResultant α T f) = _
  rw [hr, ← resultant_map_map, ← natDegree_map_eq_of_injective hi,
    ← natDegree_map_eq_of_injective hi h, hg, hh, resultant_subsetPoly_compl]

/-- The same element is the product of evaluations of the complementary
factor at the selected roots. -/
theorem coe_subsetResultant_eq_prod_eval (h : (coefficientRing α T)[X])
    (hh : h.map (algebraMap (coefficientRing α T) E) = subsetPoly α Tᶜ) :
    ((subsetResultant α T f).val : E) = ∏ i ∈ T, aeval (α i) h := by
  rw [coe_subsetResultant α T hf]
  simp only [← eval_map_algebraMap, hh, subsetPoly, eval_prod, eval_sub, eval_X, eval_C,
    crossProduct]

theorem subsetResultant_ne_zero (hinj : Function.Injective α) :
    subsetResultant α T f ≠ 0 := by
  intro hz
  have hc := coe_subsetResultant α T hf
  rw [hz] at hc
  exact crossProduct_ne_zero hinj T hc.symm

variable {L : Type*} [Field L] [CharZero L] {k m : ℕ}

omit [DecidableEq ι] in
/-- All embeddings take the complete product of root factors to the same
integer polynomial after scalar extension. -/
theorem subsetPoly_all_comp_embedding (j : E →ₐ[ℚ] L) :
    subsetPoly (j ∘ α) Finset.univ = f.map (algebraMap ℤ L) := by
  have hcomp : algebraMap ℤ L = j.toRingHom.comp (algebraMap ℤ E) := Subsingleton.elim _ _
  rw [hcomp, ← Polynomial.map_map, hf]
  simp only [subsetPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- For the embedding matching the chosen roots to the ordered subset U,
the image of the resultant is the corresponding cross product. No matching
of the remaining roots needs to be specified. -/
theorem eval_subsetResultant_of_selected (t : Fin k ↪ ι) (ht : Finset.univ.map t = T)
    (g : Fin m ≃ ι) (j : E →ₐ[ℚ] L) (U : Set.powersetCard (Fin m) k)
    (e : subsetField ℚ α T →ₐ[ℚ] L)
    (he : ∃ F : E →ₐ[ℚ] L, (∀ y, e y = F y.val) ∧
      (∀ i, F (α (t i)) = j (α (g (Set.powersetCard.ofFinEmbEquiv.symm U i))))) :
    e (subsetResultant α T f).val = crossProduct (j ∘ α ∘ g) U.val := by
  obtain ⟨F, he, hroot⟩ := he
  rw [he, coe_subsetResultant α T hf]
  change F.toRingHom (crossProduct α T) = crossProduct ((j ∘ α) ∘ g) U.val
  rw [map_crossProduct, crossProduct_comp_equiv]
  apply crossProduct_eq_of_subsetPoly_eq
  · have hU : Finset.univ.map (Set.powersetCard.ofFinEmbEquiv.symm U).toEmbedding = U.val :=
      congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply U)
    rw [← ht, ← hU]
    simp only [subsetPoly, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact congrArg (fun x : L => X - C x) (hroot i)
  · exact (subsetPoly_all_comp_embedding α hf F).trans (subsetPoly_all_comp_embedding α hf j).symm

variable [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (ρ : (E ≃ₐ[ℚ] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[ℚ] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)

include hact hinj hfull

/-- The norm of the actual resultant in the subset field, viewed in an
algebraically closed field, is the signed power of a Vandermonde square. -/
theorem norm_subsetResultant [IsAlgClosed L] (t : Fin k ↪ ι) (ht : Finset.univ.map t = T)
    (g : Fin m ≃ ι) (j : E →ₐ[ℚ] L) (hk : 1 ≤ k) :
    algebraMap ℚ L (Algebra.norm ℚ (subsetResultant α T f).val) =
      (-1 : L) ^ (m.choose 2 * (m - 2).choose (k - 1)) *
        ((Matrix.vandermonde (j ∘ α ∘ g)).det ^ 2) ^ (m - 2).choose (k - 1) := by
  classical
  obtain ⟨e, he⟩ := orderedEmbeddings ρ hact hinj hfull T t ht g j
  rw [Algebra.norm_eq_prod_embeddings, ← prod_crossProduct hk (j ∘ α ∘ g)]
  symm
  exact Fintype.prod_equiv e _ _ fun U =>
    (eval_subsetResultant_of_selected α T hf t ht g j U (e U) (he U)).symm

end RootSubsetFields

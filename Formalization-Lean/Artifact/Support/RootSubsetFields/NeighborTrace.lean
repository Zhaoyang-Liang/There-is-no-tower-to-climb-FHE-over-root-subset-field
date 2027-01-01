import Artifact.Support.Polynomial.TwoRootTrace
import Artifact.Support.RootSubsetFields.FactorCoefficients
import Artifact.Support.RootSubsetFields.Resultant

/-! # The trace over a grid of root replacements -/

namespace RootSubsetFields
open Polynomial RSFBase

variable {ι R L : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Field L]

/-- Once the first factor is prescribed, cancellation in the complete product
identifies the image of the complementary factor. -/
theorem map_complementary_factor {f : ℤ[X]} {g h : R[X]} (σ : R →+* L)
    (β : ι → L) (U : Finset ι) (hp : g * h = f.map (algebraMap ℤ R))
    (hf : f.map (algebraMap ℤ L) = subsetPoly β Finset.univ)
    (hg : g.map σ = subsetPoly β U) :
    h.map σ = subsetPoly β Uᶜ := by
  apply mul_left_cancel₀ (subsetPoly_monic β U).ne_zero
  rw [show subsetPoly β U * subsetPoly β Uᶜ = subsetPoly β Finset.univ from
    Finset.prod_mul_prod_compl U _, ← hg, ← Polynomial.map_mul, hp, Polynomial.map_map,
    show σ.comp (algebraMap ℤ R) = algebraMap ℤ L from Subsingleton.elim _ _, hf]

/-- Split labels in the two parts of a partition give a complete family
of scalar evaluations and their sum computes the relative trace. -/
theorem exists_trace_evaluations_of_subset {g h : R[X]} (σ : R →+* L)
    (β : ι → L) (hinj : Function.Injective β) (U : Finset ι) (hmg : g.Monic) (hmh : h.Monic)
    (hg : g.map σ = subsetPoly β U) (hh : h.map σ = subsetPoly β Uᶜ) :
    ∃ w : (↑U × ↑(Uᶜ : Finset ι)) → (TwoRoot.Quotient g h →+* L),
      (∀ p r, w p (algebraMap R (TwoRoot.Quotient g h) r) = σ r) ∧
      (∀ p, w p (TwoRoot.generator g h false) = β p.1) ∧
      (∀ p, w p (TwoRoot.generator g h true) = β p.2) ∧
      (∀ z, σ (Algebra.trace R (TwoRoot.Quotient g h) z) = ∑ p, w p z) := by
  refine TwoRoot.exists_trace_evaluations hmg hmh σ
    (x := fun i : U => β i) (y := fun j : (Uᶜ : Finset ι) => β j)
    (hinj.comp Subtype.val_injective) (hinj.comp Subtype.val_injective) ?_ ?_ ?_ ?_
  · intro i
    rw [hg, eval_subsetPoly_eq_zero_iff hinj]
    exact i.property
  · intro i
    rw [hh, eval_subsetPoly_eq_zero_iff hinj]
    exact i.property
  · rw [← hmg.natDegree_map σ, hg, natDegree_subsetPoly, Fintype.card_coe]
  · rw [← hmh.natDegree_map σ, hh, natDegree_subsetPoly, Fintype.card_coe]

variable {E : Type*} [Field E] [CharZero E] [CharZero L]

set_option synthInstance.maxHeartbeats 100000 in
/-- For an embedding selecting U, the two residue classes evaluate at an
arbitrary selected and unselected root. The trace is the sum over all those
pairs, without a choice of ordering of the roots in either part. -/
theorem exists_neighbor_evaluations (α : ι → E) (T : Finset ι) (hinj : Function.Injective α)
    {f : ℤ[X]} (hf : f.map (algebraMap ℤ E) = subsetPoly α Finset.univ)
    (g h : (coefficientRing α T)[X])
    (hg : g.map (algebraMap (coefficientRing α T) E) = subsetPoly α T)
    (hmg : g.Monic) (hmh : h.Monic) (hp : g * h = f.map (algebraMap ℤ (coefficientRing α T)))
    (j : E →ₐ[ℚ] L) (U : Finset ι) (e : subsetField ℚ α T →ₐ[ℚ] L)
    (he : ∀ n, e (coeffIn ℚ α T n) = j ((subsetPoly α U).coeff n)) :
    ∃ w : (↑U × ↑(Uᶜ : Finset ι)) → (TwoRoot.Quotient g h →+* L),
      (∀ p (r : coefficientRing α T),
        w p (algebraMap (coefficientRing α T) (TwoRoot.Quotient g h) r) = e r.val) ∧
      (∀ p, w p (TwoRoot.generator g h false) = j (α p.1)) ∧
      (∀ p, w p (TwoRoot.generator g h true) = j (α p.2)) ∧
      (∀ z, e (Algebra.trace (coefficientRing α T) (TwoRoot.Quotient g h) z).val = ∑ p, w p z) := by
  let σ := e.toRingHom.comp (algebraMap (coefficientRing α T) (subsetField ℚ α T))
  have hg' : g.map σ = subsetPoly (j ∘ α) U := by
    rw [show g.map σ = _ from map_factor_of_coeffIn α T g hg j U e he]
    simp only [subsetPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have hh' := map_complementary_factor σ (j ∘ α) U hp
    (subsetPoly_all_comp_embedding α hf j).symm hg'
  exact exists_trace_evaluations_of_subset σ (j ∘ α) (j.injective.comp hinj) U hmg hmh hg' hh'

end RootSubsetFields

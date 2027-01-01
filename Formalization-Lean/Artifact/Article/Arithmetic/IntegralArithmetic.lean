import Artifact.Article.Bases.IntegralCoordinates
import Artifact.Support.RootSubsetFields.IntegralProduct
import Artifact.Support.Polynomial.GridReduceLinear

/-! # Integral change of basis and multiplication by coefficient extraction -/

noncomputable section
namespace RSF
open Matrix Module Set RSFBase RootSubsetFields MvPolynomial

variable {m k : ℕ} {R : Type*} [CommRing R]

/-- Both polynomial identities refer to exactly the same bases. -/
structure BasisArithmetic (h : k ≤ m) (B S : Basis (powersetCard (Fin m) k) ℤ R) : Prop where
  conversion : ∀ z : R, (vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det *
    monomialCombination h (B.equivFun z) = alternantCombination h (S.equivFun z)
  product : ∀ z w : R,
    gridReduce (intTrinomial m) (alternantCombination h (S.equivFun z) *
      monomialCombination h (B.equivFun w)) = alternantCombination h (S.equivFun (z * w))

/-- The two hypotheses of the coefficient algorithms are consequences
of full symmetry and the basis construction. -/
theorem trinomial_basis_arithmetic (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (h : T.card ≤ m)
    (t : Fin T.card ↪ Roots (trinomial m)) (ht : Finset.univ.map t = T) :
    let p := trinomial m
    ∃ B S : Basis (powersetCard (Fin m) T.card) ℤ (coefficientRing (root p) T),
      (∀ J, ((B J).val : p.SplittingField) =
        monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) (root p ∘ t)) ∧
      (∀ J, ((S J).val : p.SplittingField) =
        schurValue ((tupleSubsetEquiv h).symm J) (root p ∘ t)) ∧
      BasisArithmetic h B S := by
  intro p
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  obtain ⟨b, s, hb, hs⟩ := integralCoordinates hm hev h T t ht
  let B := b.reindex (tupleSubsetEquiv h)
  let S := s.reindex (tupleSubsetEquiv h)
  have hB (J) : ((B J).val : p.SplittingField) =
      monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) (root p ∘ t) := by
    rw [show B = _ from rfl, Basis.reindex_apply, hb]
  have hS (J) : ((S J).val : p.SplittingField) =
      schurValue ((tupleSubsetEquiv h).symm J) (root p ∘ t) := by
    rw [show S = _ from rfl, Basis.reindex_apply, hs]
  have hS' (J) : aeval (root p ∘ t) (schurPolynomial ((tupleSubsetEquiv h).symm J)) =
      ((S J).val : p.SplittingField) := by
    rw [hS]
    exact aeval_schurPolynomial ((distinct p).comp t.injective) _
  have hx : subsetPoly (root p ∘ t) Finset.univ = subsetPoly (root p) T := by
    refine Eq.trans ?_ (congrArg (subsetPoly (root p)) ht)
    simp only [subsetPoly, Finset.prod_map, Function.comp_apply]
  have hα (i : Roots p) : Polynomial.aeval (root p i) (intTrinomial m) = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ, intTrinomial_map]
    exact (Polynomial.mem_rootSet.mp i.property).2
  have hc : Fintype.card (Roots p) = m := Nat.card_eq_fintype_card.symm.trans (root_count hm)
  let j := AlgHom.id ℚ p.SplittingField
  obtain ⟨e, he⟩ := embeddings_by_subset (action p) (acts p) (distinct p)
    (trinomial_full_action hm hev) T j
  refine ⟨B, S, hB, hS, ?_, ?_⟩
  · exact basis_change_integer (distinct p) hx (intTrinomial_monic hm) (intTrinomial_degree hm)
      (by omega) hα j e (fun U => (he U).1) hc h B S hB hS'
  · exact gridReduce_basis_product (distinct p) hx (intTrinomial_monic hm) (intTrinomial_degree hm)
      (by omega) hα j e (fun U => (he U).1) hc h B S hB hS'

variable {B S : Basis (powersetCard (Fin m) k) ℤ R} {h : k ≤ m}

theorem BasisArithmetic.read_conversion (H : BasisArithmetic h B S) (z : R) (J : (powersetCard (Fin m) k)) :
    coeff (alternantExponent J 1) ((vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det *
      monomialCombination h (B.equivFun z)) = S.repr z J :=
  (sorted_coeff_of_eq_alternant (H.conversion z) J).1

theorem BasisArithmetic.read_product (H : BasisArithmetic h B S) (z w : R) (J : (powersetCard (Fin m) k)) :
    coeff (alternantExponent J 1) (gridReduce (intTrinomial m)
      (alternantCombination h (S.equivFun z) * monomialCombination h (B.equivFun w))) =
        S.repr (z * w) J :=
  (sorted_coeff_of_eq_alternant (H.product z w) J).1

/-- All products may be accumulated before the one reduction and extraction. -/
theorem BasisArithmetic.sum_products (H : BasisArithmetic h B S) {ι : Type*} [Fintype ι]
    (z w : ι → R) :
    gridReduce (intTrinomial m) (∑ i, alternantCombination h (S.equivFun (z i)) *
      monomialCombination h (B.equivFun (w i))) =
        alternantCombination h (S.equivFun (∑ i, z i * w i)) := by
  rw [gridReduce_sum, map_sum]
  simp only [H.product]
  simp only [alternantCombination, Finset.sum_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

end RSF

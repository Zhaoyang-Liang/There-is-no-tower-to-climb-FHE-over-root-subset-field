import Artifact.Support.RootSubsetFields.AlternantReduction
import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.LinearAlgebra.VandermondeDegree

/-! # The integral polynomial identities for conversion and multiplication -/

namespace RootSubsetFields
open Matrix MvPolynomial Module RSFBase Set

variable {ι E L : Type*} [Fintype ι] [Field E] [CharZero E] [Field L] [CharZero L]
    {k m : ℕ} {α : ι → E} {T : Finset ι} {x : Fin k → E} {f : Polynomial ℤ}

omit [Fintype ι] in
/-- A monomial basis expansion represents the original order element. -/
theorem aeval_monomialCombination_of_basis (h : k ≤ m)
    (B : Basis (powersetCard (Fin m) k) ℤ (coefficientRing α T))
    (hB : ∀ J, ((B J).val : E) =
      monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) x)
    (z : coefficientRing α T) :
    aeval x (monomialCombination h (fun J => B.repr z J)) = (z.val : E) := by
  let σ := (subsetField ℚ α T).val.toRingHom.comp (coefficientRing α T).val.toRingHom
  have hz := congrArg σ (B.sum_repr z)
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at hz
  rw [monomialCombination, map_sum]
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, aeval_C, aeval_monomialSymmValue, ← hB]
  rfl

variable (hinj : Function.Injective α) (hx : subsetPoly x Finset.univ = subsetPoly α T)
    (hf : f.Monic) (hd : f.natDegree = m) (hm : 0 < m)
    (hα : ∀ i, Polynomial.aeval (α i) f = 0)
    (j : E →ₐ[ℚ] L) (e : powersetCard ι k → (subsetField ℚ α T →ₐ[ℚ] L))
    (he : ∀ U n, e U (coeffIn ℚ α T n) = j ((subsetPoly α U.val).coeff n))
    (hc : Fintype.card ι = m) (h : k ≤ m)
    (B S : Basis (powersetCard (Fin m) k) ℤ (coefficientRing α T))
    (hB : ∀ J, ((B J).val : E) =
      monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) x)
    (hS : ∀ J, aeval x (schurPolynomial ((tupleSubsetEquiv h).symm J)) = ((S J).val : E))

omit [Fintype ι] in
private theorem embedded_root (hα : ∀ i, Polynomial.aeval (α i) f = 0)
    (j : E →ₐ[ℚ] L) (i : ι) : Polynomial.aeval ((j ∘ α) i) f = 0 := by
  change Polynomial.aeval (j.toRingHom.toIntAlgHom (α i)) f = 0
  rw [Polynomial.aeval_algHom_apply, hα, map_zero]

include hinj hx hf hd hm hα he hc hB hS

/-- No division in the coefficient ring is needed. High powers may be reduced
in any variable, and every repeated tuple is handled by the determinant. -/
theorem gridReduce_basis_product (z w : coefficientRing α T) :
    gridReduce f (alternantCombination h (fun J => S.repr z J) *
      monomialCombination h (fun J => B.repr w J)) =
        alternantCombination h (fun J => S.repr (z * w) J) := by
  refine gridReduce_eq_alternant_of_orderings (β := j ∘ α) hf hd hm
    (j.injective.comp hinj) hc (embedded_root hα j) h _ _ ?_ ?_
  · intro t ht
    have hz : (vandermonde (j ∘ α ∘ t)).det = 0 := by
      obtain ⟨r, s, heq, hne⟩ := Function.not_injective_iff.mp ht
      exact det_vandermonde_eq_zero_iff.mpr ⟨r, s, congrArg (j ∘ α) heq, hne⟩
    rw [map_mul, aeval_alternantCombination_int, Function.comp_assoc, hz, zero_mul, zero_mul]
  · intro U t
    simp only [Function.comp_apply]
    have hy := subsetPoly_ordered_of_embedding (α := α) t j
    have hq := aeval_symmetric_of_coeffIn hx j hy (e U) (he U)
      (monomialCombination_isSymmetric h _) (aeval_monomialCombination_of_basis h B hB w)
    rw [map_mul, aeval_alternantCombination_of_basis hx j hy (e U) (he U) h S hS,
      aeval_alternantCombination_of_basis hx j hy (e U) (he U) h S hS, hq,
      Subalgebra.coe_mul, map_mul, mul_assoc]

/-- The change of basis is an unreduced polynomial identity over the integers. -/
theorem basis_change_integer (z : coefficientRing α T) :
    (vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det *
      monomialCombination h (fun J => B.repr z J) =
      alternantCombination h (fun J => S.repr z J) := by
  let P := (vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det *
      monomialCombination h (fun J => B.repr z J)
  have hdeg (i : Fin k) : degreeOf i P < f.natDegree := by
    have hu := degreeOf_vandermonde_prod_mul_le h _ (degreeOf_monomialCombination_le h
      (fun J => B.repr z J)) (Finset.Subset.refl (vandermondePairs k)) i
    rw [prod_vandermondePairs] at hu
    exact (hu.trans_lt (Nat.sub_lt hm Nat.one_pos)).trans_eq hd.symm
  have hdet (v : Fin k → L) : aeval v P =
      (vandermonde v).det * aeval v (monomialCombination h (fun J => B.repr z J)) := by
    simp [P, det_vandermonde]
  change P = _
  rw [← gridReduce_eq_self hf P hdeg]
  refine gridReduce_eq_alternant_of_orderings (β := j ∘ α) hf hd hm
    (j.injective.comp hinj) hc (embedded_root hα j) h _ _ ?_ ?_
  · intro t ht
    rw [hdet, det_vandermonde_eq_zero_iff.mpr ?_, zero_mul]
    obtain ⟨r, s, heq, hne⟩ := Function.not_injective_iff.mp ht
    exact ⟨r, s, congrArg (j ∘ α) heq, hne⟩
  · intro U t
    simp only [Function.comp_apply]
    have hy := subsetPoly_ordered_of_embedding (α := α) t j
    rw [hdet, aeval_alternantCombination_of_basis hx j hy (e U) (he U) h S hS,
      aeval_symmetric_of_coeffIn hx j hy (e U) (he U) (monomialCombination_isSymmetric h _)
        (aeval_monomialCombination_of_basis h B hB z)]

end RootSubsetFields

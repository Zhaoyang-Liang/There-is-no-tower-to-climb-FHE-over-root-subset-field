import Artifact.Support.Analysis.AlternantCoeff
import Artifact.Support.RootSubsetFields.SymmetricEvaluation

/-! # Alternant evaluations of integral Schur coordinates -/

namespace RSFBase
open MvPolynomial Matrix

variable {k m : ℕ} {L : Type*} [Field L]

/-- Including tuples with repetitions, the alternant polynomial evaluates
to the Vandermonde determinant times the Schur polynomial combination. -/
theorem aeval_alternantCombination_int (h : k ≤ m)
    (u : Set.powersetCard (Fin m) k → ℤ) (y : Fin k → L) :
    aeval y (alternantCombination h u) =
      (vandermonde y).det * ∑ J, (u J : L) *
        aeval y (schurPolynomial ((tupleSubsetEquiv h).symm J)) := by
  have hdet : aeval y (vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det =
      (vandermonde y).det := by simp [det_vandermonde]
  rw [alternantCombination, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, aeval_C, alternant_eq_det_mul_schurPolynomial, map_mul, hdet]
  exact mul_left_comm _ _ _

end RSFBase

namespace RootSubsetFields
open MvPolynomial Matrix RSFBase

variable {ι E L : Type*} [Field E] [CharZero E] [Field L] [CharZero L] {k m : ℕ}

/-- The coordinates of any element of the coefficient ring give precisely
its embedded value when the corresponding Schur polynomials are evaluated. -/
theorem aeval_alternantCombination_of_basis {α : ι → E} {T U : Finset ι}
    {x : Fin k → E} (hx : subsetPoly x Finset.univ = subsetPoly α T)
    {y : Fin k → L} (j : E →ₐ[ℚ] L)
    (hy : subsetPoly y Finset.univ = (subsetPoly α U).map j.toRingHom)
    (e : subsetField ℚ α T →ₐ[ℚ] L)
    (he : ∀ n, e (coeffIn ℚ α T n) = j ((subsetPoly α U).coeff n))
    (hk : k ≤ m) (S : Module.Basis (Set.powersetCard (Fin m) k) ℤ (coefficientRing α T))
    (hS : ∀ J, aeval x (schurPolynomial ((tupleSubsetEquiv hk).symm J)) = ((S J).val : E))
    (z : coefficientRing α T) :
    aeval y (alternantCombination hk (fun J => S.repr z J)) = (vandermonde y).det * e z.val := by
  let σ := e.toRingHom.comp (algebraMap (coefficientRing α T) (subsetField ℚ α T))
  have hz := congrArg σ (S.sum_repr z)
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at hz
  rw [aeval_alternantCombination_int]
  congr 1
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun J _ => congrArg ((S.repr z J : L) * ·) ?_
  exact aeval_symmetric_of_coeffIn hx j hy e he (schurPolynomial_isSymmetric _) (hS J)

end RootSubsetFields

import Artifact.Support.LinearAlgebra.GridAxisPass
import Artifact.Support.Polynomial.GridNTTReduce

/-! # Realizing monic reduction by independent coordinate passes -/

noncomputable section
namespace RSFBase
open Matrix Polynomial

variable {k n b : ℕ} {R : Type*} [CommRing R]

/-- The column of the one-variable map, expressed in the power basis. -/
def gridColumnPolynomial (M : Matrix (Fin n) (Fin n) R) (j : Fin n) : R[X] :=
  ∑ i, C (M i j) * X ^ i.val

/-- The tensor power applies the polynomial specified by the corresponding
column to each exponent in each variable. -/
theorem gridPolynomial_tensorPowerMatrix (M : Matrix (Fin n) (Fin n) R)
    (u : (Fin k → Fin n) → R) :
    gridPolynomial (tensorPowerMatrix k M *ᵥ u) =
      ∑ y, MvPolynomial.C (u y) * ∏ a : Fin k,
        Polynomial.aeval (MvPolynomial.X a : MvPolynomial (Fin k) R)
          (gridColumnPolynomial M (y a)) := by
  simp only [gridPolynomial, Matrix.mulVec, dotProduct, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [gridColumnPolynomial, map_sum, map_mul, Polynomial.aeval_C,
    map_pow, Polynomial.aeval_X, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    tensorPowerMatrix_apply, map_mul, map_prod, Finset.prod_mul_distrib]
  rw [mul_comm _ (MvPolynomial.C (u y)), mul_assoc]
  rfl

/-- The one-variable columns only need to be specified for exponents
strictly below b. Initial coefficients outside that box vanish. -/
theorem gridReduce_eq_axisPass (f : R[X]) (M : Matrix (Fin n) (Fin n) R)
    (hb : b ≤ n) (hM : ∀ j : Fin n, j.val < b →
      gridColumnPolynomial M j = X ^ j.val %ₘ f)
    (p : MvPolynomial (Fin k) R) (hp : ∀ a, p.degreeOf a < b) :
    gridReduce f p = gridPolynomial ((Finset.univ : Finset (Fin k)).toList.foldr
      (gridAxisPass M) (gridCoeffs n p)) := by
  have hs : p.support ⊆ Finset.univ.map (tupleExponent k n) := by
    intro d hd
    let a (i : Fin k) : Fin n :=
      ⟨d i, ((MvPolynomial.monomial_le_degreeOf i hd).trans_lt (hp i)).trans_le hb⟩
    exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩
  rw [← tensorPowerMatrix_eq_gridAxisPass, gridPolynomial_tensorPowerMatrix, gridReduce,
    Finset.sum_subset hs, Finset.sum_map]
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : tupleExponent k n y ∈ p.support
    · unfold gridCoeffs
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : (y i).val < b := (MvPolynomial.monomial_le_degreeOf i hy).trans_lt (hp i)
      rw [hM _ hi]
      rfl
    · rw [gridCoeffs, MvPolynomial.notMem_support_iff.mp hy, map_zero, zero_mul, zero_mul]
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul]

end RSFBase

import Artifact.Support.LinearAlgebra.TensorPowerMatrix
import Artifact.Support.Analysis.MonomialExpansion
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Vandermonde

/-! # The tensor number-theoretic transform over a field -/

noncomputable section
namespace RSFBase
open MvPolynomial Matrix

variable {k n : ℕ}

section Coefficients

variable {R : Type*} [CommSemiring R]

/-- Coefficients with each exponent strictly below n. -/
def gridCoeffs (n : ℕ) (P : MvPolynomial (Fin k) R) (d : Fin k → Fin n) : R :=
  coeff (tupleExponent k n d) P

/-- The polynomial whose full coefficient array is the given box. -/
def gridPolynomial (u : (Fin k → Fin n) → R) : MvPolynomial (Fin k) R :=
  ∑ d, monomial (tupleExponent k n d) (u d)

theorem gridCoeffs_gridPolynomial (u : (Fin k → Fin n) → R) :
    gridCoeffs n (gridPolynomial u) = u := by
  funext d
  rw [gridCoeffs, gridPolynomial, coeff_sum, Fintype.sum_eq_single d]
  · simp
  · intro e he
    exact (coeff_monomial _ _ _).trans (ite_eq_right ((tupleExponent k n).injective.ne he))

theorem gridPolynomial_gridCoeffs (n : ℕ) (P : MvPolynomial (Fin k) R)
    (hP : ∀ i, degreeOf i P < n) :
    gridPolynomial (gridCoeffs n P) = P := by
  have hs : P.support ⊆ Finset.univ.map (tupleExponent k n) := by
    intro d hd
    let a (i : Fin k) : Fin n := ⟨d i, (monomial_le_degreeOf i hd).trans_lt (hP i)⟩
    exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩
  symm
  refine P.as_sum.trans ?_
  rw [Finset.sum_subset hs, Finset.sum_map]
  · rfl
  · intro d _ hd
    rw [notMem_support_iff.mp hd, map_zero]

theorem gridCoeffs_sum {ι : Type*} [Fintype ι] (n : ℕ)
    (P : ι → MvPolynomial (Fin k) R) :
    gridCoeffs n (∑ i, P i) = ∑ i, gridCoeffs n (P i) := by
  funext d
  simp [gridCoeffs, coeff_sum, Finset.sum_apply]

end Coefficients

section Transform

variable {K : Type*} [Field K]

/-- The one-dimensional transform uses the successive powers of ζ as nodes. -/
def nttMatrix (n : ℕ) (ζ : K) : Matrix (Fin n) (Fin n) K :=
  vandermonde fun i => ζ ^ i.val

theorem nttMatrix_apply (ζ : K) (i j : Fin n) :
    nttMatrix n ζ i j = ζ ^ (i.val * j.val) := by
  rw [nttMatrix, vandermonde_apply, pow_mul]

/-- Orthogonality in one dimension. A primitive root implies that n is invertible. -/
theorem nttMatrix_inv_mul {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ((n : K)⁻¹ • nttMatrix n ζ⁻¹) * nttMatrix n ζ = 1 := by
  ext i j : 1
  let _ : NeZero n := ⟨(Fin.pos i).ne'⟩
  have hn : (n : K) ≠ 0 := hζ.neZero'.out
  have hz : ζ ^ i.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))
  have ht (l : Fin n) : ((n : K)⁻¹ • nttMatrix n ζ⁻¹) i l * nttMatrix n ζ l j =
      (n : K)⁻¹ * (ζ ^ j.val / ζ ^ i.val) ^ l.val := by
    rw [Matrix.smul_apply, smul_eq_mul, nttMatrix_apply, nttMatrix_apply,
      Nat.mul_comm l.val j.val, div_eq_mul_inv, mul_pow, inv_pow, inv_pow,
      ← pow_mul, ← pow_mul, mul_assoc, mul_comm _ ((ζ ^ (i.val * l.val))⁻¹)]
  rw [Matrix.mul_apply]
  simp only [ht, ← Finset.mul_sum]
  by_cases hij : i = j
  · subst j
    simp [div_self hz, inv_mul_cancel₀ hn]
  · have hne : ζ ^ j.val / ζ ^ i.val ≠ 1 := fun h =>
      hij (Fin.ext (hζ.pow_inj i.isLt j.isLt ((div_eq_one_iff_eq hz).mp h).symm))
    have hp : (ζ ^ j.val / ζ ^ i.val) ^ n = 1 := by
      rw [div_pow, pow_right_comm ζ j.val n, pow_right_comm ζ i.val n, hζ.pow_eq_one,
        one_pow, one_pow, div_one]
    have he := (mul_eq_zero.mp ((geom_sum_mul _ n).trans (sub_eq_zero.mpr hp))).resolve_right
      (sub_ne_zero.mpr hne)
    rw [Fin.sum_univ_eq_sum_range (fun a => (ζ ^ j.val / ζ ^ i.val) ^ a), he,
      mul_zero, Matrix.one_apply_ne hij]

/-- Apply the same transform along each axis. -/
def gridNTT (ζ : K) (u : (Fin k → Fin n) → K) : (Fin k → Fin n) → K :=
  tensorPowerMatrix k (nttMatrix n ζ) *ᵥ u

/-- The inverse uses reciprocal nodes and one factor of n⁻¹ per axis. -/
def gridINTT (ζ : K) (u : (Fin k → Fin n) → K) : (Fin k → Fin n) → K :=
  tensorPowerMatrix k ((n : K)⁻¹ • nttMatrix n ζ⁻¹) *ᵥ u

theorem gridNTT_apply (ζ : K) (u : (Fin k → Fin n) → K) (ν : Fin k → Fin n) :
    gridNTT ζ u ν = ∑ d, u d * ζ ^ (∑ i, (ν i).val * (d i).val) := by
  simp only [gridNTT, Matrix.mulVec, dotProduct, tensorPowerMatrix_apply, nttMatrix_apply,
    Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem gridINTT_apply (ζ : K) (u : (Fin k → Fin n) → K) (d : Fin k → Fin n) :
    gridINTT ζ u d = (n : K)⁻¹ ^ k * ∑ ν, u ν * ζ⁻¹ ^ (∑ i, (ν i).val * (d i).val) := by
  simp only [gridINTT, Matrix.mulVec, dotProduct, tensorPowerMatrix_apply,
    Matrix.smul_apply, smul_eq_mul, nttMatrix_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp_rw [Nat.mul_comm (d _).val]
  rw [mul_assoc, mul_comm _ (u ν)]

theorem gridINTT_gridNTT {ζ : K} (hζ : IsPrimitiveRoot ζ n) (u : (Fin k → Fin n) → K) :
    gridINTT ζ (gridNTT ζ u) = u := by
  rw [gridINTT, gridNTT, Matrix.mulVec_mulVec, ← tensorPowerMatrix_mul, nttMatrix_inv_mul hζ,
    tensorPowerMatrix_one, Matrix.one_mulVec]

theorem gridNTT_gridINTT {ζ : K} (hζ : IsPrimitiveRoot ζ n) (u : (Fin k → Fin n) → K) :
    gridNTT ζ (gridINTT ζ u) = u := by
  have he := mul_eq_one_comm.mp (nttMatrix_inv_mul hζ)
  rw [gridNTT, gridINTT, Matrix.mulVec_mulVec, ← tensorPowerMatrix_mul, he,
    tensorPowerMatrix_one, Matrix.one_mulVec]

/-- Applying the tensor transform to a coefficient array evaluates its polynomial. -/
theorem gridNTT_aeval (ζ : K) (u : (Fin k → Fin n) → K) (ν : Fin k → Fin n) :
    gridNTT ζ u ν = aeval (fun i => ζ ^ (ν i).val) (gridPolynomial u) := by
  rw [gridPolynomial, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [aeval_monomial, Algebra.algebraMap_self_apply, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  simp only [tensorPowerMatrix_apply, nttMatrix, vandermonde_apply]
  rfl

theorem gridNTT_gridCoeffs (ζ : K) (P : MvPolynomial (Fin k) K)
    (hP : ∀ i, degreeOf i P < n) (ν : Fin k → Fin n) :
    gridNTT ζ (gridCoeffs n P) ν = aeval (fun i => ζ ^ (ν i).val) P := by
  rw [gridNTT_aeval, gridPolynomial_gridCoeffs _ _ hP]

/-- If the ordinary product fits inside the box, inverting the pointwise
product gives its coefficients without cyclic wraparound. -/
theorem gridINTT_mul {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (P Q : MvPolynomial (Fin k) K) (hP : ∀ i, degreeOf i P < n)
    (hQ : ∀ i, degreeOf i Q < n) (hPQ : ∀ i, degreeOf i (P * Q) < n) :
    gridINTT ζ (gridNTT ζ (gridCoeffs n P) * gridNTT ζ (gridCoeffs n Q)) =
      gridCoeffs n (P * Q) := by
  have he : gridNTT ζ (gridCoeffs n P) * gridNTT ζ (gridCoeffs n Q) =
      gridNTT ζ (gridCoeffs n (P * Q)) := by
    funext ν
    rw [Pi.mul_apply, gridNTT_gridCoeffs ζ P hP, gridNTT_gridCoeffs ζ Q hQ,
      gridNTT_gridCoeffs ζ _ hPQ, map_mul]
  rw [he, gridINTT_gridNTT hζ]

end Transform
end RSFBase

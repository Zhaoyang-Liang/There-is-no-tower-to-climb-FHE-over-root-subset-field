import Artifact.Support.LinearAlgebra.GridNTT
import Artifact.Support.Combinatorics.SignedFrequency
import Artifact.Support.Analysis.AlternantCoeff

/-! # Tensor NTT multiplication using increasing frequency tuples -/

noncomputable section
namespace RSFBase
open Set MvPolynomial Matrix

variable {k m n : ℕ}

section Symmetry

variable {R : Type*} [CommRing R]
variable (h : k ≤ m) (v : powersetCard (Fin m) k → R)

theorem aeval_alternantCombination_perm (x : Fin k → R) (σ : Equiv.Perm (Fin k)) :
    aeval (x ∘ σ) (alternantCombination h v) =
      (Equiv.Perm.sign σ : ℤ) • aeval x (alternantCombination h v) := by
  rw [aeval_alternantCombination, aeval_alternantCombination, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  let A := Matrix.of fun i j => x i ^ (((tupleSubsetEquiv h).symm J j).val + j.val)
  change v J * (A.submatrix σ id).det = (Equiv.Perm.sign σ : ℤ) • (v J * A.det)
  rw [Matrix.det_permute, zsmul_eq_mul, mul_left_comm]

/-- Repetition gives two equal rows even when −1 = 1 in the coefficient ring. -/
theorem aeval_alternantCombination_repeated (x : Fin k → R) (hx : ¬ Function.Injective x) :
    aeval x (alternantCombination h v) = 0 := by
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hx
  rw [aeval_alternantCombination]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [alternant, Matrix.det_zero_of_row_eq hij (by funext l; simp only [Matrix.of_apply, he]),
    mul_zero]

theorem aeval_monomialCombination_perm (x : Fin k → R) (σ : Equiv.Perm (Fin k)) :
    aeval (x ∘ σ) (monomialCombination h v) = aeval x (monomialCombination h v) := by
  simp only [aeval_monomialCombination, monomialSymmValue_comp]

/-- The product has individual degrees at most 2m−k−1. -/
theorem degreeOf_alternant_monomial_lt (u : powersetCard (Fin m) k → R) (i : Fin k) :
    degreeOf i (alternantCombination h v * monomialCombination h u) < 2 * m - k := by
  refine (degreeOf_mul_le _ _ _).trans_lt ?_
  have ha := degreeOf_alternantCombination_lt h v i
  have hb := degreeOf_monomialCombination_le h u i
  omega

end Symmetry

variable {K : Type*} [Field K]

/-- One multiplication per strictly increasing frequency tuple, then signed
extension to the whole grid and one tensor inverse transform. -/
def gridProduct (ζ : K) (A B : (Fin k → Fin n) → K) : (Fin k → Fin n) → K :=
  gridINTT ζ (signedFrequencyExtension (compressedProducts (gridNTT ζ A) (gridNTT ζ B)))

/-- Given an alternating first factor and symmetric second factor on the
evaluation grid, the compressed products recover the ordinary polynomial product. -/
theorem gridProduct_of_aeval {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (P Q : MvPolynomial (Fin k) K) (hP : ∀ i, degreeOf i P < n)
    (hQ : ∀ i, degreeOf i Q < n) (hPQ : ∀ i, degreeOf i (P * Q) < n)
    (hA : ∀ (x : Fin k → K) (σ : Equiv.Perm (Fin k)), aeval (x ∘ σ) P =
      (Equiv.Perm.sign σ : ℤ) • aeval x P)
    (hz : ∀ x : Fin k → K, ¬ Function.Injective x → aeval x P = 0)
    (hB : ∀ (x : Fin k → K) (σ : Equiv.Perm (Fin k)), aeval (x ∘ σ) Q = aeval x Q) :
    gridProduct ζ (gridCoeffs n P) (gridCoeffs n Q) = gridCoeffs n (P * Q) := by
  rw [gridProduct, signedFrequencyExtension_compressedProducts]
  · exact gridINTT_mul hζ P Q hP hQ hPQ
  · intro ν σ
    rw [gridNTT_gridCoeffs ζ P hP, gridNTT_gridCoeffs ζ P hP]
    exact hA (fun i => ζ ^ (ν i).val) σ
  · intro ν hν
    rw [gridNTT_gridCoeffs ζ P hP]
    apply hz
    exact fun hi => hν fun _ _ he => hi (congrArg (fun l : Fin n => ζ ^ l.val) he)
  · intro ν σ
    rw [gridNTT_gridCoeffs ζ Q hQ, gridNTT_gridCoeffs ζ Q hQ]
    exact hB (fun i => ζ ^ (ν i).val) σ

/-- Multiplication of the two expansions in the paper, with no condition
on the characteristic except the existence of the indicated root. -/
theorem gridProduct_alternant_monomial {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (h : k ≤ m) (hn : 2 * m - k ≤ n) (v u : powersetCard (Fin m) k → K) :
    gridProduct ζ (gridCoeffs n (alternantCombination h v))
      (gridCoeffs n (monomialCombination h u)) =
    gridCoeffs n (alternantCombination h v * monomialCombination h u) := by
  refine gridProduct_of_aeval hζ _ _ ?_ ?_
    (fun i => (degreeOf_alternant_monomial_lt h v u i).trans_le hn)
    (aeval_alternantCombination_perm h v) (aeval_alternantCombination_repeated h v)
    (aeval_monomialCombination_perm h u)
  · intro i
    exact (degreeOf_alternantCombination_lt h v i).trans_le (by omega)
  · intro i
    have hi := Fin.pos i
    exact (degreeOf_monomialCombination_le h u i).trans_lt (by omega)

section Batch

variable {ι : Type*} [Fintype ι]

/-- Sum the products on the compressed grid before performing any extension
or inverse transform. -/
def gridSumProducts (ζ : K) (A B : ι → (Fin k → Fin n) → K) : (Fin k → Fin n) → K :=
  gridINTT ζ (signedFrequencyExtension
    (∑ i, compressedProducts (gridNTT ζ (A i)) (gridNTT ζ (B i))))

theorem gridSumProducts_eq_sum (ζ : K) (A B : ι → (Fin k → Fin n) → K) :
    gridSumProducts ζ A B = ∑ i, gridProduct ζ (A i) (B i) := by
  rw [gridSumProducts, signedFrequencyExtension_sum, gridINTT, Matrix.mulVec_sum]
  rfl

/-- One inverse transform also suffices for a finite sum of products. -/
theorem gridSumProducts_alternant_monomial {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (h : k ≤ m) (hn : 2 * m - k ≤ n) (v u : ι → powersetCard (Fin m) k → K) :
    gridSumProducts ζ (fun i => gridCoeffs n (alternantCombination h (v i)))
      (fun i => gridCoeffs n (monomialCombination h (u i))) =
    gridCoeffs n (∑ i, alternantCombination h (v i) * monomialCombination h (u i)) := by
  rw [gridSumProducts_eq_sum, gridCoeffs_sum]
  exact Finset.sum_congr rfl fun i _ => gridProduct_alternant_monomial hζ h hn (v i) (u i)

/-- Reading the output array as a polynomial recovers the exact product. -/
theorem gridPolynomial_gridProduct_alternant_monomial {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (h : k ≤ m) (hn : 2 * m - k ≤ n) (v u : powersetCard (Fin m) k → K) :
    gridPolynomial (gridProduct ζ (gridCoeffs n (alternantCombination h v))
      (gridCoeffs n (monomialCombination h u))) =
    alternantCombination h v * monomialCombination h u := by
  rw [gridProduct_alternant_monomial hζ h hn]
  exact gridPolynomial_gridCoeffs _ _ fun i =>
    (degreeOf_alternant_monomial_lt h v u i).trans_le hn

theorem gridPolynomial_sum {R : Type*} [CommSemiring R] (A : ι → (Fin k → Fin n) → R) :
    gridPolynomial (∑ i, A i) = ∑ i, gridPolynomial (A i) := by
  simp only [gridPolynomial, Finset.sum_apply, map_sum]
  rw [Finset.sum_comm]

/-- The same polynomial identity after accumulating all products. -/
theorem gridPolynomial_gridSumProducts_alternant_monomial {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (h : k ≤ m) (hn : 2 * m - k ≤ n) (v u : ι → powersetCard (Fin m) k → K) :
    gridPolynomial (gridSumProducts ζ (fun i => gridCoeffs n (alternantCombination h (v i)))
      (fun i => gridCoeffs n (monomialCombination h (u i)))) =
    ∑ i, alternantCombination h (v i) * monomialCombination h (u i) := by
  rw [gridSumProducts_eq_sum, gridPolynomial_sum]
  exact Finset.sum_congr rfl fun i _ =>
    gridPolynomial_gridProduct_alternant_monomial hζ h hn (v i) (u i)

end Batch
end RSFBase

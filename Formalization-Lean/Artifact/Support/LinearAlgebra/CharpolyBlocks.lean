import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Weighted multiplication matrices in a product of algebras -/

noncomputable section
namespace RSFBase
open Matrix Module

variable {I ι N N' : Type*} {J : I → Type*}
variable [Fintype I] [Fintype ι] [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable {F L : Type*} [CommRing F] [CommRing L] [Algebra F L]

/-- The determinant of a block diagonal matrix, allowing different block sizes. -/
theorem det_blockDiagonal_sigma [DecidableEq I] (M : ∀ i, Matrix (J i) (J i) L) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by
  let _ : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin I).injective
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype (β := J) i).symm]
  congr 1
  ext j k
  exact blockDiagonal'_apply_eq M i j k

/-- Characteristic polynomials multiply for a family of blocks of arbitrary sizes. -/
theorem charpoly_blockDiagonal_sigma [DecidableEq I] (M : ∀ i, Matrix (J i) (J i) L) :
    (blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  have hc : (blockDiagonal' M).charmatrix = blockDiagonal' fun i => (M i).charmatrix := by
    simp only [charmatrix, RingHom.mapMatrix_apply, blockDiagonal'_map _ _ (map_zero _),
      Matrix.scalar_apply]
    rw [← blockDiagonal'_diagonal (fun i (_ : J i) => (Polynomial.X : Polynomial L)),
      ← blockDiagonal'_sub]
    rfl
  rw [charpoly, hc, det_blockDiagonal_sigma]
  rfl

variable {B : Type*} [CommRing B] [Algebra F B]

/-- A single basis change works for every multiplication matrix, so it also
works for linear combinations with coefficients in an arbitrary extension ring. -/
theorem charpoly_sum_smul_leftMulMatrix_basis [Nontrivial F]
    (b : Basis N F B) (d : Basis N' F B) (x : ι → B) (c : ι → L) :
    (∑ j, c j • (Algebra.leftMulMatrix b (x j)).map (algebraMap F L)).charpoly =
      (∑ j, c j • (Algebra.leftMulMatrix d (x j)).map (algebraMap F L)).charpoly := by
  let P := (b.toMatrix d).map (algebraMap F L)
  let Q := (d.toMatrix b).map (algebraMap F L)
  have hQP : Q * P = 1 := by
    rw [show Q * P = (d.toMatrix b * b.toMatrix d).map (algebraMap F L) from Matrix.map_mul.symm,
      d.toMatrix_mul_toMatrix_flip b, Matrix.map_one _ (map_zero _) (map_one _)]
  let M := ∑ j, c j • (Algebra.leftMulMatrix d (x j)).map (algebraMap F L)
  have he : P * M * Q =
      ∑ j, c j • (Algebra.leftMulMatrix b (x j)).map (algebraMap F L) := by
    rw [show P * M = ∑ j, P * (c j • (Algebra.leftMulMatrix d (x j)).map (algebraMap F L))
      from Matrix.mul_sum _ _ _, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P, Q, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
      Algebra.leftMulMatrix_apply, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  have hcard := Fintype.card_congr (b.indexEquiv d)
  rw [← he, Matrix.charpoly_mul_comm_of_le _ _ hcard.ge, ← Matrix.mul_assoc, hQP,
    Matrix.one_mul, hcard, Nat.sub_self, pow_zero, one_mul]

variable {A : I → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]

/-- In the product basis, multiplication acts separately on every factor. -/
theorem leftMulMatrix_product_basis [DecidableEq I]
    (e : B ≃ₐ[F] (∀ i, A i)) (d : ∀ i, Basis (J i) F (A i)) (x : B) :
    Algebra.leftMulMatrix ((Pi.basis d).map e.symm.toLinearEquiv) x =
      blockDiagonal' fun i => Algebra.leftMulMatrix (d i) (e x i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Algebra.leftMulMatrix_eq_repr_mul, Basis.map_repr, Basis.map_apply,
    LinearEquiv.trans_apply]
  change (Pi.basis d).repr (e (x * e.symm (Pi.basis d ⟨j, b⟩))) ⟨i, a⟩ = _
  rw [map_mul, AlgEquiv.apply_symm_apply, Pi.basis_repr, Pi.basis_apply, Pi.mul_apply]
  by_cases h : i = j
  · subst j
    simp only [Pi.single_eq_same, blockDiagonal'_apply_eq, Algebra.leftMulMatrix_eq_repr_mul]
  · simp only [Pi.single_eq_of_ne h, mul_zero, map_zero, Finsupp.zero_apply,
      blockDiagonal'_apply_ne _ _ _ h]

/-- Block factorization of the characteristic polynomial of a weighted sum
of multiplication matrices. Polynomial rings are allowed as coefficient rings. -/
theorem charpoly_sum_smul_leftMulMatrix_pi [Nontrivial F]
    (e : B ≃ₐ[F] (∀ i, A i)) (b : Basis N F B) (d : ∀ i, Basis (J i) F (A i))
    (x : ι → B) (c : ι → L) :
    (∑ j, c j • (Algebra.leftMulMatrix b (x j)).map (algebraMap F L)).charpoly =
      ∏ i, (∑ j, c j • (Algebra.leftMulMatrix (d i) (e (x j) i)).map
        (algebraMap F L)).charpoly := by
  classical
  rw [charpoly_sum_smul_leftMulMatrix_basis b ((Pi.basis d).map e.symm.toLinearEquiv),
    ← charpoly_blockDiagonal_sigma]
  congr 1
  ext ⟨i, a⟩ ⟨l, z⟩
  by_cases h : i = l
  · subst l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      leftMulMatrix_product_basis, blockDiagonal'_apply_eq]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      leftMulMatrix_product_basis, blockDiagonal'_apply_ne _ _ _ h, map_zero,
      smul_zero, Finset.sum_const_zero]

end RSFBase

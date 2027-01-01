import Artifact.Support.LinearAlgebra.Compound
import Artifact.Support.LinearAlgebra.SchurValue
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic

/-! # Changing an alternant basis by monic polynomials

A family of monic polynomials of successive degrees has an invertible
coefficient matrix. Its maximal minors give the corresponding change of basis
for normalized alternants by the Cauchy–Binet formula.
-/

noncomputable section
namespace RSFBase

open Matrix Polynomial Module Set

variable {R : Type*} [CommRing R] {k m : ℕ}

/-- The coefficient vector of each polynomial is a column. -/
def powerCoefficientMatrix (Q : Fin m → R[X]) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => (Q j).coeff i.val

/-- Successive monic degrees give an upper triangular matrix with diagonal 1. -/
theorem det_powerCoefficientMatrix (Q : Fin m → R[X]) (hQ : ∀ j, (Q j).Monic)
    (hd : ∀ j, (Q j).natDegree = j.val) : (powerCoefficientMatrix Q).det = 1 := by
  have ht : (powerCoefficientMatrix Q).IsUpperTriangular := by
    intro i j hji
    apply coeff_eq_zero_of_natDegree_lt
    rw [hd]
    exact hji
  rw [Matrix.det_of_isUpperTriangular ht]
  exact Finset.prod_eq_one fun i _ => by
    change (Q i).coeff i.val = 1
    rw [← hd i]
    exact (hQ i).coeff_natDegree

/-- Compounds over a commutative ring preserve invertibility. -/
theorem isUnit_compound {I : Type*} [Fintype I] [LinearOrder I] (k : ℕ)
    {A : Matrix I I R} (hA : IsUnit A) : IsUnit (compound k A) := by
  apply IsUnit.of_mul_eq_one (compound k A⁻¹)
  rw [← compound_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
    compound, Matrix.toLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]

variable {E : Type*} [Field E] [Algebra R E]

/-- Polynomial evaluation factors through the rectangular matrix of powers. -/
theorem evalMatrix_eq_power_mul (x : Fin k → E) (Q : Fin m → R[X])
    (hd : ∀ j, (Q j).natDegree < m) :
    (Matrix.of fun i j => (Q j).eval₂ (algebraMap R E) (x i)) =
      (Matrix.of fun i (j : Fin m) => x i ^ j.val) *
        (powerCoefficientMatrix Q).map (algebraMap R E) := by
  ext i j
  rw [Matrix.of_apply, eval₂_eq_sum_range' _ (hd j), Matrix.mul_apply,
    ← Fin.sum_univ_eq_sum_range (fun n => algebraMap R E ((Q j).coeff n) * x i ^ n)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Cauchy–Binet for a maximal minor uses all rows of the first matrix. -/
theorem det_maximal_minor_mul (A : Matrix (Fin k) (Fin m) E)
    (B : Matrix (Fin m) (Fin m) R) (J : powersetCard (Fin m) k) :
    ((A * B.map (algebraMap R E)).submatrix id (powersetCard.ofFinEmbEquiv.symm J)).det =
      ∑ U : powersetCard (Fin m) k,
        (A.submatrix id (powersetCard.ofFinEmbEquiv.symm U)).det *
          algebraMap R E (compound k B U J) := by
  have he := det_submatrix_mul_eq_sum A (B.map (algebraMap R E))
    (powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono (id : Fin k → Fin k) strictMono_id)) J
  simp only [Equiv.symm_apply_apply] at he
  simp only [compound_entry, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.submatrix_map] at he ⊢
  exact he

omit [Algebra R E] in
/-- Normalized ordinary power minors are the Schur values. -/
theorem det_maximal_power_minor (h : k ≤ m) {x : Fin k → E}
    (hx : Function.Injective x) (J : powersetCard (Fin m) k) :
    ((Matrix.of fun i (j : Fin m) => x i ^ j.val).submatrix id
      (powersetCard.ofFinEmbEquiv.symm J)).det =
        (vandermonde x).det * schurValue ((tupleSubsetEquiv h).symm J) x := by
  obtain ⟨a, rfl⟩ := (tupleSubsetEquiv h).surjective J
  rw [Equiv.symm_apply_apply, schurValue, mul_div_cancel₀ _
    (det_vandermonde_ne_zero_iff.mpr hx)]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, tupleSubsetEquiv_column]
  rfl


/-- Evaluating any monic triangular family gives a basis of normalized
alternants whenever the Schur values are a basis. No division in R is used. -/
theorem basis_of_normalized_monic_minors (h : k ≤ m) {x : Fin k → E}
    (hx : Function.Injective x) (Q : Fin m → R[X]) (hQ : ∀ j, (Q j).Monic)
    (hd : ∀ j, (Q j).natDegree = j.val) {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] E) (hf : Function.Injective f) (s : Basis (RectTuple k m) R M)
    (hs : ∀ a, f (s a) = schurValue a x)
    (B : powersetCard (Fin m) k → M)
    (hB : ∀ J, (vandermonde x).det * f (B J) =
      ((Matrix.of fun i j => (Q j).eval₂ (algebraMap R E) (x i)).submatrix id
        (powersetCard.ofFinEmbEquiv.symm J)).det) :
    ∃ b : Basis (powersetCard (Fin m) k) R M, ∀ J, b J = B J := by
  let e := s.reindex (tupleSubsetEquiv h)
  let T := compound k (powerCoefficientMatrix Q)
  have ht : IsUnit T := isUnit_compound k <| (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [det_powerCoefficientMatrix Q hQ hd]
    exact isUnit_one
  have he (J : powersetCard (Fin m) k) : B J = ∑ U, T U J • e U := by
    apply hf
    rw [map_sum]
    apply mul_left_cancel₀ (det_vandermonde_ne_zero_iff.mpr hx)
    rw [hB, evalMatrix_eq_power_mul _ _ (fun j => (hd j).trans_lt j.isLt),
      det_maximal_minor_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    rw [det_maximal_power_minor h hx, map_smul, Algebra.smul_def, Basis.reindex_apply,
      hs, mul_assoc, mul_comm (schurValue _ _)]
  have ht' : e.toMatrix B = T := by
    ext i j
    rw [Basis.toMatrix_apply, he, map_sum, Finsupp.finsetSum_apply]
    simp [Basis.repr_self, Finsupp.single_apply]
  have hb : IsUnit (e.det B) := by
    rw [Basis.det_apply, ht']
    exact (Matrix.isUnit_iff_isUnit_det _).mp ht
  obtain ⟨hli, hsp⟩ := (e.is_basis_iff_det).mpr hb
  exact ⟨Basis.mk hli hsp.ge, fun i => Basis.mk_apply hli hsp.ge i⟩

end RSFBase

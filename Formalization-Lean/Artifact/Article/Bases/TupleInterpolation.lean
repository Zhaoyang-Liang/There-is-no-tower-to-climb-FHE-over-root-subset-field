import Artifact.Article.Bases.TupleMonomialMatrix
import Artifact.Support.RootSubsetFields.TupleInterpolation

/-! # Interpolation from increasing tuples to all ordered tuples -/

namespace RSF

open RSFBase RootSubsetFields Set

variable {m k : ℕ}

/-- Restricting an orbit expansion of the extension columns to increasing
rows gives a right inverse to the square monomial evaluation matrix. -/
private theorem monomialMatrix_right_inverse (h : k ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) :
    let C := Matrix.of fun J T => tupleExtensionCoefficient h v T J
    tupleExtension k v = tupleMonomialMatrix h v * C ∧ monomialMatrix h v * C = 1 := by
  intro C
  have he : tupleExtension k v = tupleMonomialMatrix h v * C := by
    ext I T
    rw [Matrix.mul_apply]
    exact tupleExtension_column_expansion_eq h v T I
  have hs := tupleExtension_increasing (k := k) hv
  rw [he, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    tupleMonomialMatrix_increasing, Matrix.submatrix_id_id] at hs
  exact ⟨he, hs⟩

/-- The entries are coefficients of the interpolation polynomial itself. -/
theorem monomialMatrix_inv_eq_coefficient (h : k ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) :
    (monomialMatrix h v)⁻¹ = Matrix.of fun J T => tupleExtensionCoefficient h v T J :=
  Matrix.inv_eq_right_inv (monomialMatrix_right_inverse h hv).2

/-- The monomial matrix is invertible for any distinct complex grid points. -/
theorem isUnit_det_monomialMatrix (h : k ≤ m) {v : Fin m → ℂ} (hv : Function.Injective v) :
    IsUnit (monomialMatrix h v).det := by
  exact Matrix.isUnit_det_of_right_inverse (monomialMatrix_right_inverse h hv).2

/-- Interpolating the values of each monomial orbit sum recovers its values
on all ordered tuples, including those with repeated coordinates. -/
theorem tupleExtension_mul_monomialMatrix (h : k ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) :
    tupleExtension k v * monomialMatrix h v = tupleMonomialMatrix h v := by
  obtain ⟨he, hC⟩ := monomialMatrix_right_inverse h hv
  rw [he, Matrix.mul_assoc, mul_eq_one_comm.mp hC, Matrix.mul_one]

/-- The extension matrix factors through the inverse monomial matrix. -/
theorem tupleExtension_eq_mul_inv (h : k ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) :
    tupleExtension k v = tupleMonomialMatrix h v * (monomialMatrix h v)⁻¹ := by
  rw [← tupleExtension_mul_monomialMatrix h hv, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_monomialMatrix h hv), Matrix.mul_one]

end RSF

import Artifact.Support.LinearAlgebra.CompoundNorms

/-! # The two Gram determinants of selected rows -/

namespace RSFBase
open Matrix Set

variable {k : ℕ} {I J : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

/-- With a transpose, Cauchy–Binet sums the squares of the selected minors. -/
theorem det_selected_mul_transpose {R : Type*} [CommRing R] (A : Matrix I J R)
    (T : powersetCard I k) :
    let B := A.submatrix (powersetCard.ofFinEmbEquiv.symm T) id
    (B * Bᵀ).det = ∑ U, compound k A T U ^ 2 := by
  change ((A * Aᵀ).submatrix (powersetCard.ofFinEmbEquiv.symm T)
    (powersetCard.ofFinEmbEquiv.symm T)).det = _
  rw [← compound_entry, compound_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [compound_entry, compound_entry, ← transpose_submatrix, det_transpose, sq]

/-- With an adjoint the same contraction sums the squared absolute values. -/
theorem det_selected_mul_conjTranspose (A : Matrix I J ℂ) (T : powersetCard I k) :
    let B := A.submatrix (powersetCard.ofFinEmbEquiv.symm T) id
    (B * Bᴴ).det = ((∑ U, ‖compound k A T U‖ ^ 2 : ℝ) : ℂ) :=
  (sum_sq_compound_row_eq_det A T).symm

end RSFBase

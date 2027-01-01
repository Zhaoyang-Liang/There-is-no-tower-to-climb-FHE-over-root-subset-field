import Artifact.Support.LinearAlgebra.ExteriorPower

/-! # Matrix convention for exterior powers

Row and column subsets are enumerated in increasing order. The identities
also apply to rectangular matrices and use the same index convention.
-/

noncomputable section
namespace RSFBase
open Set Module

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K]

/-- The matrix of the induced map in the exterior powers of the standard bases. -/
def compound (k : ℕ) (A : Matrix J I R) : Matrix (powersetCard J k) (powersetCard I k) R :=
  LinearMap.toMatrix ((Pi.basisFun R I).exteriorPower k) ((Pi.basisFun R J).exteriorPower k)
    (exteriorPower.map k (Matrix.toLin (Pi.basisFun R I) (Pi.basisFun R J) A))

theorem compound_entry (k : ℕ) (A : Matrix J I R)
    (s : powersetCard J k) (t : powersetCard I k) :
    compound k A s t = (A.submatrix (powersetCard.ofFinEmbEquiv.symm s)
      (powersetCard.ofFinEmbEquiv.symm t)).det := by
  rw [compound, RSFBase.exteriorPower_toMatrix_apply, LinearMap.toMatrix_toLin]

theorem compound_mul (k : ℕ) (A : Matrix K J R) (B : Matrix J I R) :
    compound k (A * B) = compound k A * compound k B := by
  ext s t
  simp only [Matrix.mul_apply, compound_entry, RSFBase.det_submatrix_mul_eq_sum]

theorem compound_one (k : ℕ) :
    compound k (1 : Matrix I I R) = 1 := by
  rw [compound, Matrix.toLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]

end RSFBase

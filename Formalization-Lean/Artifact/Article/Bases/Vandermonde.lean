import Artifact.Support.LinearAlgebra.SchurValue
import Artifact.Support.LinearAlgebra.Compound

/-! # Vandermonde minors for Schur evaluation at distinct points -/

noncomputable section
namespace RSF
open RSFBase Set Matrix

variable {k m : ℕ} {R : Type*} [CommRing R]

/-- Rows of the Vandermonde submatrix, in the order used by the exterior basis. -/
def selectedValues (v : Fin m → R) (s : powersetCard (Fin m) k) : Fin k → R :=
  v ∘ powersetCard.ofFinEmbEquiv.symm s

/-- The shifted exponents yield exactly the columns of the specified minor. -/
theorem vandermonde_compound_entry (h : k ≤ m) (v : Fin m → R)
    (s : powersetCard (Fin m) k) (a : RectTuple k m) :
    compound k (vandermonde v) s (tupleSubsetEquiv h a) =
      (Matrix.of fun i j : Fin k => selectedValues v s i ^ ((a j).val + j.val)).det := by
  rw [compound_entry]
  congr 1
  ext i j
  rw [submatrix_apply, vandermonde_apply, tupleSubsetEquiv_column, Matrix.of_apply]
  rfl

theorem selected_vandermonde_ne_zero [IsDomain R] {v : Fin m → R}
    (hv : Function.Injective v) (s : powersetCard (Fin m) k) :
    (vandermonde (selectedValues v s)).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr (hv.comp (powersetCard.ofFinEmbEquiv.symm s).injective)

variable {F : Type*} [Field F]

/-- Dividing the compound matrix row by its Vandermonde determinant gives
the Schur value. Multiplication by the nonzero denominator recovers the entry. -/
theorem vandermonde_compound_schur (h : k ≤ m) {v : Fin m → F} (hv : Function.Injective v)
    (s : powersetCard (Fin m) k) (a : RectTuple k m) :
    compound k (vandermonde v) s (tupleSubsetEquiv h a) =
      (vandermonde (selectedValues v s)).det * schurValue a (selectedValues v s) := by
  rw [vandermonde_compound_entry, schurValue, mul_div_cancel₀ _ (selected_vandermonde_ne_zero hv s)]

end RSF

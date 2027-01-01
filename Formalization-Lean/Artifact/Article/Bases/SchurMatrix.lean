import Artifact.Article.Bases.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Scaled Vandermonde evaluation and its inverse -/

noncomputable section
namespace RSF
open RSFBase Set Matrix

variable {k m : ℕ} {F : Type*} [Field F]

/-- Schur evaluation, with columns indexed by the inverse shifted-subset bijection. -/
def schurMatrix (h : k ≤ m) (v : Fin m → F) :
    Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) F :=
  Matrix.of fun s t => schurValue ((tupleSubsetEquiv h).symm t) (selectedValues v s)

/-- Row factors after scaling the Vandermonde matrix by a common scalar. -/
def rowFactors (k : ℕ) (c : F) (v : Fin m → F) :
    Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) F :=
  diagonal fun s => c ^ k * (vandermonde (selectedValues v s)).det

theorem rowFactors_mul_schur (h : k ≤ m) (c : F) {v : Fin m → F} (hv : Function.Injective v) :
    rowFactors k c v * schurMatrix h v = compound k (c • vandermonde v) := by
  ext s t
  obtain ⟨a, rfl⟩ := (tupleSubsetEquiv h).surjective t
  rw [rowFactors, diagonal_mul, schurMatrix, of_apply, Equiv.symm_apply_apply,
    mul_assoc, ← vandermonde_compound_schur h hv, compound_entry, compound_entry,
    submatrix_smul, Pi.smul_apply, Pi.smul_apply, det_smul, Fintype.card_fin]

theorem schurMatrix_eq (h : k ≤ m) {c : F} (hc : c ≠ 0) {v : Fin m → F}
    (hv : Function.Injective v) :
    schurMatrix h v = (rowFactors k c v)⁻¹ * compound k (c • vandermonde v) := by
  have hu : IsUnit (rowFactors k c v).det := by
    rw [rowFactors, det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun s _ =>
      mul_ne_zero (pow_ne_zero _ hc) (selected_vandermonde_ne_zero hv s))
  rw [← rowFactors_mul_schur h c hv, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, one_mul]

theorem schurMatrix_inv (h : k ≤ m) {c : F} (hc : c ≠ 0) {v : Fin m → F}
    (hv : Function.Injective v) :
    (schurMatrix h v)⁻¹ = compound k ((c • vandermonde v)⁻¹) * rowFactors k c v := by
  have hu : IsUnit (c • vandermonde v).det := by
    rw [det_smul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hc)
      (det_vandermonde_ne_zero_iff.mpr hv))
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc, rowFactors_mul_schur h c hv, ← compound_mul, nonsing_inv_mul _ hu,
    compound, Matrix.toLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]

/-- The diagonal factor is the minor on the first k columns. -/
theorem rowFactors_entry (h : k ≤ m) (c : F) (v : Fin m → F) (s : powersetCard (Fin m) k) :
    rowFactors k c v s s =
      ((c • vandermonde v).submatrix (powersetCard.ofFinEmbEquiv.symm s) (Fin.castLE h)).det := by
  rw [rowFactors, diagonal_apply_eq, submatrix_smul, Pi.smul_apply, Pi.smul_apply, det_smul,
    Fintype.card_fin]
  rfl

end RSF

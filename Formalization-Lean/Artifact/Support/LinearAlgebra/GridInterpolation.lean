import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Interpolating values on a rectangular grid -/

noncomputable section
namespace RSFBase
open Matrix

variable {K F : Type*} [Field K] [Field F] {k n : ℕ}

/-- Value of the polynomial with coefficient matrix C at the point (u,v). -/
def gridValue (C : Matrix (Fin k) (Fin n) K) (u v : K) : K :=
  ∑ a, ∑ b, C a b * u ^ a.val * v ^ b.val

theorem map_gridValue (φ : K →+* F) (C : Matrix (Fin k) (Fin n) K) (u v : K) :
    φ (gridValue C u v) = gridValue (C.map φ) (φ u) (φ v) := by
  simp only [gridValue, map_sum, map_mul, map_pow, Matrix.map_apply]

/-- The matrix evaluation W_in C W_outᵀ computes exactly these rectangular sums. -/
theorem gridValue_eq (C : Matrix (Fin k) (Fin n) K) (u : Fin k → K) (v : Fin n → K)
    (i : Fin k) (j : Fin n) :
    gridValue C (u i) (v j) = (vandermonde u * C * (vandermonde v)ᵀ) i j := by
  rw [Matrix.mul_assoc]
  simp only [gridValue, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
    Finset.mul_sum, mul_left_comm, mul_assoc]

/-- Coefficients from the two Vandermonde inverses. -/
def gridInterpolate (u : Fin k → K) (v : Fin n → K) (A : Matrix (Fin k) (Fin n) K) :
    Matrix (Fin k) (Fin n) K :=
  (vandermonde u)⁻¹ * A * ((vandermonde v)⁻¹)ᵀ

variable {u : Fin k → K} {v : Fin n → K}

theorem gridInterpolate_eval (hu : Function.Injective u) (hv : Function.Injective v)
    (A : Matrix (Fin k) (Fin n) K) :
    vandermonde u * gridInterpolate u v A * (vandermonde v)ᵀ = A := by
  have hu' := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu)
  have hv' := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hv)
  rw [gridInterpolate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu',
    Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hv',
    Matrix.transpose_one, Matrix.mul_one]

theorem gridValue_interpolate (hu : Function.Injective u) (hv : Function.Injective v)
    (A : Matrix (Fin k) (Fin n) K) (i : Fin k) (j : Fin n) :
    gridValue (gridInterpolate u v A) (u i) (v j) = A i j := by
  rw [gridValue_eq, gridInterpolate_eval hu hv]

theorem gridInterpolate_unique (hu : Function.Injective u) (hv : Function.Injective v)
    (A C : Matrix (Fin k) (Fin n) K) (h : ∀ i j, gridValue C (u i) (v j) = A i j) :
    C = gridInterpolate u v A := by
  have he : vandermonde u * C * (vandermonde v)ᵀ = A :=
    Matrix.ext fun i j => (gridValue_eq C u v i j).symm.trans (h i j)
  have hu' := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu)
  have hv' := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hv)
  rw [gridInterpolate, ← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu', Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ hv', Matrix.transpose_one, Matrix.mul_one]

end RSFBase

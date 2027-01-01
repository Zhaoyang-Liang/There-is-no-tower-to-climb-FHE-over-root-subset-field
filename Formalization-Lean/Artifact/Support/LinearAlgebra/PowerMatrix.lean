import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Reduction of power matrices over a monic polynomial -/

namespace RSFBase
open Matrix Polynomial

/-- At roots of a monic polynomial, every power column is a linear combination
of the columns with exponents below the degree. All coefficients lie in the
base ring, even when the roots are evaluated in a larger ring. -/
theorem powerMatrix_factor {k m : ℕ} {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    (p : R[X]) (hp : p.Monic) (hm : p.natDegree = m) (x : Fin k → E)
    (hx : ∀ i, aeval (x i) p = 0) (d : Fin k → ℕ) :
    ∃ B : Matrix (Fin m) (Fin k) R,
      (Matrix.of fun i j => x i ^ d j) =
        (Matrix.of fun i (r : Fin m) => x i ^ r.val) * B.map (algebraMap R E) := by
  let B : Matrix (Fin m) (Fin k) R :=
    Matrix.of fun r j => ((X ^ d j) %ₘ p).coeff r.val
  refine ⟨B, ?_⟩
  ext i j
  have hdeg : p.degree ≤ (m : WithBot ℕ) := hm ▸ degree_le_natDegree
  have heval : aeval (x i) ((X ^ d j) %ₘ p) = x i ^ d j := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, hx, zero_mul, sub_zero, map_pow, aeval_X]
  rw [Matrix.of_apply, ← heval, ← sum_modByMonic_coeff hp hdeg, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [B, Matrix.map_apply, Matrix.of_apply, ← C_mul_X_pow_eq_monomial, map_mul,
    aeval_C, map_pow, aeval_X, mul_comm]

end RSFBase

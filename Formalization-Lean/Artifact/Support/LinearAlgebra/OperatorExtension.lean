import Artifact.Support.LinearAlgebra.RowOperator
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Euclidean estimates for a sampled matrix and an extension operator -/

namespace RSFBase
open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι τ κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype τ] [Fintype κ]
    [DecidableEq ι] [DecidableEq τ]

omit [DecidableEq τ] in
/-- Discarding rows, without duplicating any, cannot increase the norm. -/
theorem norm_submatrix_rows_le (M : Matrix κ ι 𝕜) (s : τ → κ)
    (hs : Function.Injective s) : ‖M.submatrix s id‖ ≤ ‖M‖ := by
  refine (l2_opNorm_le_iff_sum_sq _ (norm_nonneg _)).mpr fun u => ?_
  have h := (l2_opNorm_le_iff_sum_sq M (norm_nonneg _)).mp le_rfl u
  refine le_trans ?_ h
  classical
  exact Finset.sum_le_sum_of_injOn s hs.injOn (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

omit [DecidableEq τ] in
/-- A coordinate expansion that does not decrease lengths cannot decrease
the operator norm when composed on the left. -/
theorem l2_opNorm_le_of_expansion (P : Matrix τ ι 𝕜)
    (hp : ∀ u, (∑ i, ‖u i‖ ^ 2) ≤ ∑ j, ‖(P *ᵥ u) j‖ ^ 2)
    (M : Matrix ι ι 𝕜) : ‖M‖ ≤ ‖P * M‖ := by
  refine (l2_opNorm_le_iff_sum_sq _ (norm_nonneg _)).mpr fun u => ?_
  have h := hp (M *ᵥ u)
  rw [mulVec_mulVec] at h
  exact h.trans ((l2_opNorm_le_iff_sum_sq _ (norm_nonneg _)).mp le_rfl u)

/-- If the scaled transform factors as T P and as c E M, invert the two
square factors to compare M⁻¹ with the extension matrix E. -/
theorem norm_inv_le_of_extension (T : Matrix τ τ 𝕜) (P E : Matrix τ ι 𝕜)
    (M : Matrix ι ι 𝕜) (c : 𝕜) (hT : IsUnit T.det) (hM : IsUnit M.det)
    (hp : ∀ u, (∑ i, ‖u i‖ ^ 2) ≤ ∑ j, ‖(P *ᵥ u) j‖ ^ 2)
    (he : T * P = c • (E * M)) :
    ‖M⁻¹‖ ≤ ‖T⁻¹‖ * (‖c‖ * ‖E‖) := by
  have h : P * M⁻¹ = T⁻¹ * (c • E) := by
    rw [← Matrix.one_mul P, ← nonsing_inv_mul T hT, Matrix.mul_assoc _ T P, he,
      Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
  refine (l2_opNorm_le_of_expansion P hp _).trans ?_
  rw [h, ← norm_smul]
  exact l2_opNorm_mul _ _

end RSFBase

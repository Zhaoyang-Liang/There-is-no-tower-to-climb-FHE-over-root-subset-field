import Artifact.Support.LinearAlgebra.RowOperator

namespace RSFBase
open Matrix
open scoped Matrix.Norms.L2Operator

variable {𝕜 m n l o : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype l] [Fintype o]
  [DecidableEq m] [DecidableEq n] [DecidableEq l] [DecidableEq o]

private theorem l2_opNorm_transpose_le (A : Matrix m n 𝕜) : ‖Aᵀ‖ ≤ ‖A‖ := by
  refine (l2_opNorm_le_iff_sum_sq Aᵀ (norm_nonneg _)).mpr fun u => ?_
  rw [mulVec_transpose]
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_sum_sq_vecMul_le A u) 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_comm] at hu

/-- Transposition preserves the Euclidean operator norm over both ℝ and ℂ. -/
theorem l2_opNorm_transpose (A : Matrix m n 𝕜) : ‖Aᵀ‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_transpose_le A) ?_
  simpa only [transpose_transpose] using l2_opNorm_transpose_le Aᵀ

omit [DecidableEq m] [DecidableEq l] in
private theorem l2_opNorm_submatrix_equiv_le (A : Matrix m n 𝕜)
    (e : l ≃ m) (f : o ≃ n) : ‖A.submatrix e f‖ ≤ ‖A‖ := by
  refine (l2_opNorm_le_iff_sum_sq _ (norm_nonneg _)).mpr fun u => ?_
  rw [submatrix_mulVec_equiv]
  have hu := (l2_opNorm_le_iff_sum_sq A (norm_nonneg _)).mp le_rfl (u ∘ f.symm)
  simp only [Function.comp_apply] at hu ⊢
  rw [e.sum_comp (fun i => ‖(A *ᵥ u ∘ f.symm) i‖ ^ 2)]
  rwa [f.symm.sum_comp (fun i => ‖u i‖ ^ 2)] at hu

omit [DecidableEq m] [DecidableEq l] in
/-- Permuting rows and columns preserves the Euclidean operator norm. -/
theorem l2_opNorm_submatrix_equiv (A : Matrix m n 𝕜)
    (e : l ≃ m) (f : o ≃ n) : ‖A.submatrix e f‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_submatrix_equiv_le A e f) ?_
  have h := l2_opNorm_submatrix_equiv_le (A.submatrix e f) e.symm f.symm
  have he : (A.submatrix e f).submatrix e.symm f.symm = A := by ext; simp
  rwa [he] at h

end RSFBase

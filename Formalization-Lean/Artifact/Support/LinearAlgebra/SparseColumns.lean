import Artifact.Support.LinearAlgebra.RowOperator

/-! # Bounds from row norms and sparse columns -/

namespace RSFBase
open Matrix
open scoped Matrix.Norms.L2Operator

variable {𝕜 ι m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- A row norm ratio gives a lower bound for the right factor. -/
theorem row_norm_ratio_le_l2_opNorm (A : Matrix ι m 𝕜) (B : Matrix m n 𝕜) (i : ι)
    (h : 0 < Real.sqrt (∑ j, ‖A i j‖ ^ 2)) :
    Real.sqrt (∑ j, ‖(A * B) i j‖ ^ 2) / Real.sqrt (∑ j, ‖A i j‖ ^ 2) ≤ ‖B‖ := by
  rw [div_le_iff₀ h, mul_comm]
  exact row_norm_mul_le A B i

theorem l2_opNorm_sq_le_iff_sum_sq (A : Matrix m n 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    ‖A‖ ^ 2 ≤ C ↔ ∀ u : n → 𝕜, (∑ i, ‖(A *ᵥ u) i‖ ^ 2) ≤ C * ∑ j, ‖u j‖ ^ 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) hC, l2_opNorm_le_iff_sum_sq _ (Real.sqrt_nonneg _),
    Real.sq_sqrt hC]

/-- If every column is supported on at most d rows and each row has squared
norm at most R, the squared Euclidean operator norm is at most dR. The
supports may be convenient supersets of the actual nonzero entries. -/
theorem l2_opNorm_sq_le_of_column_support (A : Matrix m n 𝕜) (s : n → Finset m)
    {d : ℕ} (hd : ∀ j, (s j).card ≤ d) (hs : ∀ i j, i ∉ s j → A i j = 0)
    {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i, (∑ j, ‖A i j‖ ^ 2) ≤ R) :
    ‖A‖ ^ 2 ≤ (d : ℝ) * R := by
  classical
  refine (l2_opNorm_sq_le_iff_sum_sq A (by positivity)).mpr fun u => ?_
  let v := fun i j => if i ∈ s j then ‖u j‖ else 0
  have hrow (i : m) : ‖(A *ᵥ u) i‖ ^ 2 ≤ R * ∑ j, v i j ^ 2 := by
    have h : ‖(A *ᵥ u) i‖ ≤ ∑ j, ‖A i j‖ * v i j := by
      refine (norm_sum_le _ (fun j => A i j * u j)).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hmem : i ∈ s j
      · simp [v, hmem, norm_mul]
      · simp [hs i j hmem]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖A i j‖) (v i)).trans
        (mul_le_mul_of_nonneg_right (hr i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hcol (j : n) : (∑ i, v i j ^ 2) ≤ (d : ℝ) * ‖u j‖ ^ 2 := by
    calc
      _ = ∑ i, if i ∈ s j then ‖u j‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i ∈ s j <;> simp [v, h]
      _ = ((s j).card : ℝ) * ‖u j‖ ^ 2 := by
        rw [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hd j) (sq_nonneg _)
  refine (Finset.sum_le_sum (fun i _ => hrow i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_comm (d : ℝ), mul_assoc, Finset.mul_sum _ _ (d : ℝ)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcol j) hR

/-- The largest row controls the operator norm from both sides, with only a
column support factor in the upper bound. -/
theorem l2_opNorm_sq_bounds_of_max_row (A : Matrix m n 𝕜) (s : n → Finset m)
    {d : ℕ} (hd : ∀ j, (s j).card ≤ d) (hs : ∀ i j, i ∉ s j → A i j = 0)
    (i : m) (hi : ∀ t, (∑ j, ‖A t j‖ ^ 2) ≤ ∑ j, ‖A i j‖ ^ 2) :
    (∑ j, ‖A i j‖ ^ 2) ≤ ‖A‖ ^ 2 ∧ ‖A‖ ^ 2 ≤ (d : ℝ) * ∑ j, ‖A i j‖ ^ 2 := by
  refine ⟨?_, l2_opNorm_sq_le_of_column_support A s hd hs (Finset.sum_nonneg fun _ _ => sq_nonneg _) hi⟩
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (row_norm_le_l2_opNorm A i) 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h

end RSFBase

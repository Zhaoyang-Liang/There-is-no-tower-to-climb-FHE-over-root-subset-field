import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Euclidean operator norm estimates in coordinates -/

namespace RSFBase
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {𝕜 ι m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The Euclidean operator estimate in ordinary function coordinates. -/
theorem sqrt_sum_sq_mulVec_le (A : Matrix m n 𝕜) (u : n → 𝕜) :
    Real.sqrt (∑ i, ‖(A *ᵥ u) i‖ ^ 2) ≤ ‖A‖ * Real.sqrt (∑ j, ‖u j‖ ^ 2) := by
  have h : ‖(toLp 2 (A *ᵥ u) : EuclideanSpace 𝕜 m)‖ ≤
      ‖A‖ * ‖(toLp 2 u : EuclideanSpace 𝕜 n)‖ := A.l2_opNorm_mulVec (toLp 2 u)
  rwa [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h

/-- The corresponding estimate for a row vector, by the adjoint identity. -/
theorem sqrt_sum_sq_vecMul_le (A : Matrix m n 𝕜) (u : m → 𝕜) :
    Real.sqrt (∑ j, ‖(u ᵥ* A) j‖ ^ 2) ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * ‖A‖ := by
  classical
  have h := sqrt_sum_sq_mulVec_le Aᴴ (star u)
  rw [← star_vecMul, l2_opNorm_conjTranspose, mul_comm] at h
  simpa only [Pi.star_apply, norm_star] using h

/-- Right multiplication increases each Euclidean row norm by at most
the operator norm of the right factor. No finiteness of the row index is needed. -/
theorem row_norm_mul_le (A : Matrix ι m 𝕜) (B : Matrix m n 𝕜) (i : ι) :
    Real.sqrt (∑ j, ‖(A * B) i j‖ ^ 2) ≤ Real.sqrt (∑ j, ‖A i j‖ ^ 2) * ‖B‖ :=
  sqrt_sum_sq_vecMul_le B (A i)

/-- A nonnegative bound on the operator norm is equivalent to the squared
estimate for every vector of coordinates. -/
theorem l2_opNorm_le_iff_sum_sq (A : Matrix m n 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    ‖A‖ ≤ C ↔ ∀ u : n → 𝕜, (∑ i, ‖(A *ᵥ u) i‖ ^ 2) ≤ C ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  constructor
  · intro h u
    have hu : ‖(toLp 2 (A *ᵥ u) : EuclideanSpace 𝕜 m)‖ ≤
        C * ‖(toLp 2 u : EuclideanSpace 𝕜 n)‖ :=
      (A.l2_opNorm_mulVec (toLp 2 u)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have hs := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rwa [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hs
  · intro h
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
    change ‖(toLp 2 (A *ᵥ u.ofLp) : EuclideanSpace 𝕜 m)‖ ≤ C * ‖u‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)),
      EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    exact h u.ofLp

/-- Each column norm is bounded by testing on the corresponding unit vector. -/
theorem column_norm_le_l2_opNorm (A : Matrix m n 𝕜) (j : n) :
    Real.sqrt (∑ i, ‖A i j‖ ^ 2) ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one, PiLp.ofLp_single, mulVec_single_one,
    EuclideanSpace.norm_eq] at h
  exact h

/-- Each row norm is bounded by the operator norm. -/
theorem row_norm_le_l2_opNorm (A : Matrix m n 𝕜) (i : m) :
    Real.sqrt (∑ j, ‖A i j‖ ^ 2) ≤ ‖A‖ := by
  classical
  simpa only [l2_opNorm_conjTranspose, conjTranspose_apply, norm_star] using
    column_norm_le_l2_opNorm Aᴴ i

/-- In particular, every entry has norm at most the Euclidean operator norm. -/
theorem entry_norm_le_l2_opNorm (A : Matrix m n 𝕜) (i : m) (j : n) :
    ‖A i j‖ ≤ ‖A‖ := by
  have h := PiLp.norm_apply_le (toLp 2 (A.col j) : EuclideanSpace 𝕜 m) i
  rw [EuclideanSpace.norm_eq] at h
  exact h.trans (column_norm_le_l2_opNorm A j)

/-- One nonzero integral entry already forces the operator norm to be at least one. -/
theorem one_le_l2_opNorm_of_int_entry (A : Matrix m n 𝕜) (i : m) (j : n)
    (z : ℤ) (hz : z ≠ 0) (h : A i j = z) : 1 ≤ ‖A‖ := by
  refine le_trans ?_ (entry_norm_le_l2_opNorm A i j)
  rw [h, norm_intCast_eq_abs_mul_norm_one, norm_one, mul_one]
  exact_mod_cast Int.one_le_abs hz

/-- An integer-valued column need only be nonzero. -/
theorem one_le_l2_opNorm_of_int_column (A : Matrix m n 𝕜) (j : n) (h : A.col j ≠ 0)
    (hz : ∀ i, ∃ z : ℤ, A i j = z) : 1 ≤ ‖A‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  obtain ⟨z, he⟩ := hz i
  refine one_le_l2_opNorm_of_int_entry A i j z ?_ he
  exact fun h0 => hi (he.trans (by rw [h0, Int.cast_zero]; rfl))

/-- A nonzero fixed vector forces the operator norm to be at least one. -/
theorem one_le_l2_opNorm_of_fixed (A : Matrix n n 𝕜) (u : n → 𝕜) (hu : u ≠ 0)
    (h : A *ᵥ u = u) : 1 ≤ ‖A‖ := by
  let x : EuclideanSpace 𝕜 n := toLp 2 u
  have hx : x ≠ 0 := fun h0 => hu (congrArg WithLp.ofLp h0)
  have hle : ‖(toLp 2 (A *ᵥ u) : EuclideanSpace 𝕜 n)‖ ≤ ‖A‖ * ‖x‖ :=
    A.l2_opNorm_mulVec x
  rw [h] at hle
  exact le_of_mul_le_mul_right ((one_mul ‖x‖).le.trans hle) (norm_pos_iff.mpr hx)

end RSFBase

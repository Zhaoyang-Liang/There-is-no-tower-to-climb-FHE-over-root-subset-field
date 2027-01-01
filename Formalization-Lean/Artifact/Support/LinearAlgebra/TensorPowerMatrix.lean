import Artifact.Support.LinearAlgebra.OperatorReindex
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Tensor powers of matrices on ordered tuples

Multiplication and inversion are computed in the original coordinates.
For the Euclidean operator norm, separate the first coordinate via the
Kronecker product, then test on pure tensors for the opposite inequality.
-/

namespace RSFBase
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι κ μ : Type*} {R : Type*}

/-- Coordinates of the tensor power on the basis indexed by ordered tuples. -/
def tensorPowerMatrix [CommMonoid R] (k : ℕ) (V : Matrix ι κ R) :
    Matrix (Fin k → ι) (Fin k → κ) R :=
  Matrix.of fun x y => ∏ a, V (x a) (y a)

theorem tensorPowerMatrix_apply [CommMonoid R] (k : ℕ) (V : Matrix ι κ R)
    (x : Fin k → ι) (y : Fin k → κ) :
    tensorPowerMatrix k V x y = ∏ a, V (x a) (y a) := rfl

/-- Peeling off the first coordinate gives a Kronecker product. -/
theorem tensorPowerMatrix_succ [CommMonoid R] (k : ℕ) (V : Matrix ι κ R) :
    tensorPowerMatrix (k + 1) V =
      reindex (Fin.consEquiv (fun _ : Fin (k + 1) => ι))
        (Fin.consEquiv (fun _ : Fin (k + 1) => κ)) (V ⊗ₖ tensorPowerMatrix k V) := by
  ext x y
  rw [tensorPowerMatrix_apply, Fin.prod_univ_succ]
  rfl

section Semiring
variable [CommSemiring R]

/-- The zeroth tensor power always acts as the identity on the empty tuple. -/
theorem tensorPowerMatrix_zero [DecidableEq ι] (V : Matrix ι ι R) :
    tensorPowerMatrix 0 V = 1 := by
  ext x y
  simp [tensorPowerMatrix_apply, Matrix.one_apply, Subsingleton.elim x y]

theorem tensorPowerMatrix_one [DecidableEq ι] (k : ℕ) :
    tensorPowerMatrix k (1 : Matrix ι ι R) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h, tensorPowerMatrix_apply, Matrix.one_apply]
  · rw [tensorPowerMatrix_apply, Matrix.one_apply_ne h]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (Matrix.one_apply_ne ha)

theorem tensorPowerMatrix_mul [Fintype κ] (k : ℕ) (V : Matrix ι κ R) (W : Matrix κ μ R) :
    tensorPowerMatrix k (V * W) = tensorPowerMatrix k V * tensorPowerMatrix k W := by
  ext x y
  simp only [tensorPowerMatrix_apply, Matrix.mul_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

/-- Acting on a pure tensor amounts to acting on each factor. -/
theorem tensorPowerMatrix_mulVec_prod [Fintype κ] (k : ℕ) (V : Matrix ι κ R)
    (u : Fin k → κ → R) :
    tensorPowerMatrix k V *ᵥ (fun y => ∏ a, u a (y a)) =
      fun x => ∏ a, (V *ᵥ u a) (x a) := by
  funext x
  simp only [mulVec, dotProduct, tensorPowerMatrix_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

end Semiring

section Ring
variable [CommRing R] [Fintype ι] [DecidableEq ι]

theorem tensorPowerMatrix_mul_inv (k : ℕ) (V : Matrix ι ι R) (hV : IsUnit V.det) :
    tensorPowerMatrix k V * tensorPowerMatrix k V⁻¹ = 1 := by
  rw [← tensorPowerMatrix_mul, V.mul_nonsing_inv hV, tensorPowerMatrix_one]

theorem tensorPowerMatrix_inv_mul (k : ℕ) (V : Matrix ι ι R) (hV : IsUnit V.det) :
    tensorPowerMatrix k V⁻¹ * tensorPowerMatrix k V = 1 := by
  rw [← tensorPowerMatrix_mul, V.nonsing_inv_mul hV, tensorPowerMatrix_one]

theorem isUnit_det_tensorPowerMatrix (k : ℕ) (V : Matrix ι ι R) (hV : IsUnit V.det) :
    IsUnit (tensorPowerMatrix k V).det :=
  Matrix.isUnit_det_of_right_inverse (tensorPowerMatrix_mul_inv k V hV)

theorem tensorPowerMatrix_inv (k : ℕ) (V : Matrix ι ι R) (hV : IsUnit V.det) :
    (tensorPowerMatrix k V)⁻¹ = tensorPowerMatrix k V⁻¹ :=
  Matrix.inv_eq_right_inv (tensorPowerMatrix_mul_inv k V hV)

end Ring

section Norm
variable {ν 𝕜 : Type*} [RCLike 𝕜]
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [DecidableEq κ] [DecidableEq ν]

/-- Permuting rows and columns preserves the Euclidean operator norm. -/
theorem norm_reindex_l2 (e : ι ≃ μ) (f : κ ≃ ν) (V : Matrix ι κ 𝕜) :
    ‖reindex e f V‖ = ‖V‖ := by
  exact l2_opNorm_submatrix_equiv V e.symm f.symm

/-- Bounding one coordinate at a time gives the product bound for a
Kronecker product, including rectangular matrices. -/
theorem norm_kronecker_le_l2 (V : Matrix ι κ 𝕜) (W : Matrix μ ν 𝕜) :
    ‖V ⊗ₖ W‖ ≤ ‖V‖ * ‖W‖ := by
  refine (l2_opNorm_le_iff_sum_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    fun u => ?_
  let t (j : κ) (x : μ) := (W *ᵥ fun y => u (j, y)) x
  have he (i : ι) (x : μ) :
      ((V ⊗ₖ W) *ᵥ u) (i, x) = (V *ᵥ (fun j => t j x)) i := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, t,
      Finset.mul_sum, mul_assoc]
  have hV := (l2_opNorm_le_iff_sum_sq V (norm_nonneg _)).mp le_rfl
  have hW := (l2_opNorm_le_iff_sum_sq W (norm_nonneg _)).mp le_rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm, mul_pow, mul_assoc]
  simp_rw [he]
  calc
    _ ≤ ∑ x, ‖V‖ ^ 2 * ∑ j, ‖t j x‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => hV (fun j => t j x)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hW (fun y => u (j, y))

/-- Taking the tensor power does not exceed the corresponding power of
the Euclidean operator norm. -/
theorem norm_tensorPowerMatrix_le (k : ℕ) (V : Matrix ι κ 𝕜) :
    ‖tensorPowerMatrix k V‖ ≤ ‖V‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine (l2_opNorm_le_iff_sum_sq _ (by norm_num)).mpr fun u => ?_
    simp [mulVec, dotProduct, tensorPowerMatrix_apply]
  | succ k ih =>
    rw [tensorPowerMatrix_succ, norm_reindex_l2, pow_succ']
    exact (norm_kronecker_le_l2 _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- The squared Euclidean norm of a pure tensor factors coordinatewise. -/
theorem sum_sq_norm_prod_tensor (k : ℕ) (u : Fin k → ι → 𝕜) :
    (∑ x : Fin k → ι, ‖∏ a, u a (x a)‖ ^ 2) = ∏ a, ∑ i, ‖u a i‖ ^ 2 := by
  simp only [norm_prod, ← Finset.prod_pow, Fintype.prod_sum]

/-- Testing the tensor power on repeated factors gives the reverse bound.
This includes the zeroth power and spaces with empty index sets. -/
theorem norm_tensorPowerMatrix (k : ℕ) (V : Matrix ι κ 𝕜) :
    ‖tensorPowerMatrix k V‖ = ‖V‖ ^ k := by
  refine le_antisymm (norm_tensorPowerMatrix_le k V) ?_
  by_cases hk : k = 0
  · subst k
    rw [pow_zero]
    exact one_le_l2_opNorm_of_int_entry _ Fin.elim0 Fin.elim0 1 (by decide)
      (by simp [tensorPowerMatrix_apply])
  let C : ℝ := ‖tensorPowerMatrix k V‖ ^ (k : ℝ)⁻¹
  have hC : 0 ≤ C := Real.rpow_nonneg (norm_nonneg _) _
  have hCk : C ^ k = ‖tensorPowerMatrix k V‖ :=
    Real.rpow_inv_natCast_pow (norm_nonneg _) hk
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ k) hCk.le
  refine (l2_opNorm_le_iff_sum_sq V hC).mpr fun u => ?_
  have h := (l2_opNorm_le_iff_sum_sq (tensorPowerMatrix k V) (norm_nonneg _)).mp
    le_rfl (fun y => ∏ a, (fun _ : Fin k => u) a (y a))
  rw [tensorPowerMatrix_mulVec_prod k V (fun _ => u),
    sum_sq_norm_prod_tensor k (fun _ => V *ᵥ u), sum_sq_norm_prod_tensor k (fun _ => u),
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hp : 0 ≤ ∑ i, ‖(V *ᵥ u) i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ C ^ 2 * ∑ j, ‖u j‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (pow_le_pow_iff_left₀ hp ht hk).mp ?_
  rw [mul_pow, pow_right_comm C, hCk]
  exact h

/-- The inverse operator norm also raises to the tensor power. -/
theorem norm_tensorPowerMatrix_inv (k : ℕ) (V : Matrix κ κ 𝕜) (hV : IsUnit V.det) :
    ‖(tensorPowerMatrix k V)⁻¹‖ = ‖V⁻¹‖ ^ k := by
  rw [tensorPowerMatrix_inv k V hV, norm_tensorPowerMatrix]

end Norm
end RSFBase

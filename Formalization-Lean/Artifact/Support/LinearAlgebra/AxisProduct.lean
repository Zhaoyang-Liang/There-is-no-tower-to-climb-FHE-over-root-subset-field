import Artifact.Support.LinearAlgebra.Compound
import Artifact.Support.LinearAlgebra.AxisProductDef
import Artifact.Support.LinearAlgebra.AxisMinor
import Artifact.Support.LinearAlgebra.AxisScale

/-! # The product of the axis layers is the compound matrix

Each intermediate column has a closed form as normalized mixed minors. At the
two ends the rows are all identity rows and all rows of the original matrix,
respectively.
-/

noncomputable section
namespace RSFBase
open Set Matrix

variable {m : ℕ}

/-- The closed formula for an intermediate rectangular matrix. -/
def axisPartial (A : Matrix (Fin m) (Fin m) ℂ) (k a b : ℕ) (h : a + b = k) :
    Matrix (powersetCard (Fin m) a × powersetCard (Fin m) b) (powersetCard (Fin m) k) ℂ :=
  Matrix.of fun y T => axisScale a b * (axisStack A y.1 y.2 T h).det

theorem axisPartial_zero (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ)
    (y : powersetCard (Fin m) 0 × powersetCard (Fin m) k) (T : powersetCard (Fin m) k) :
    axisPartial A k 0 k (Nat.zero_add k) y T = if y.2 = T then 1 else 0 := by
  have he : axisStack A y.1 y.2 T (Nat.zero_add k) =
      (1 : Matrix (Fin m) (Fin m) ℂ).submatrix (axisLabel y.2) (axisLabel T) := by
    ext r c
    rw [axisStack_bottom _ _ _ _ _ _ (Nat.zero_le _)]
    rfl
  rw [axisPartial, Matrix.of_apply, axisScale_zero_left, one_mul, he]
  exact (compound_entry k (1 : Matrix (Fin m) (Fin m) ℂ) y.2 T).symm.trans
    (by rw [compound_one, Matrix.one_apply])

theorem axisPartial_final (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ)
    (y : powersetCard (Fin m) k × powersetCard (Fin m) 0) (T : powersetCard (Fin m) k) :
    axisPartial A k k 0 (Nat.add_zero k) y T = compound k A y.1 T := by
  have he : axisStack A y.1 y.2 T (Nat.add_zero k) = A.submatrix (axisLabel y.1) (axisLabel T) := by
    ext r c
    rw [axisStack_top _ _ _ _ _ _ _ r.isLt]
    rfl
  rw [axisPartial, Matrix.of_apply, axisScale_zero_right, one_mul, he, compound_entry]

/-- The normalized rectangular step amounts to moving one row to the top block. -/
theorem axisLayer_mul_partial (A : Matrix (Fin m) (Fin m) ℂ) (k a b : ℕ)
    (h : a + (b + 1) = k) :
    axisLayer a b A * axisPartial A k a (b + 1) h =
      axisPartial A k (a + 1) b (by omega) := by
  subst k
  ext y T
  change (axisLayer a b A *ᵥ fun z => axisPartial A (a + (b + 1)) a (b + 1) rfl z T) y = _
  rw [axisLayer_mulVec]
  let M := axisStack A y.1 y.2 T (by omega)
  have hi (i : ↥y.1.val) :
      (∑ j : ↥y.2.valᶜ, (-1 : ℂ) ^ (a - axisRank i.val y.1.val + axisRank j.val y.2.val) *
        A i.val j.val * axisPartial A (a + (b + 1)) a (b + 1) rfl
          (axisErase y.1 i, axisInsert y.2 j) T) =
        axisScale a (b + 1) * M.det := by
    unfold M
    rw [← axisStack_det_step A y.1 y.2 T i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [axisPartial, Matrix.of_apply, mul_left_comm]
  simp_rw [hi]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, powersetCard.card_eq,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc, ← div_mul_eq_mul_div,
    axisScale_succ]
  rfl

/-- The invariant holds after every prefix of the recursive product. -/
theorem axisProduct_eq_partial (A : Matrix (Fin m) (Fin m) ℂ) (k a b : ℕ)
    (h : a + b = k) : axisProduct A k a b h = axisPartial A k a b h := by
  induction a generalizing b with
  | zero =>
    have hb : b = k := by omega
    subst b
    ext y T
    rw [axisProduct_zero, axisPartial_zero]
  | succ a ih =>
    rw [axisProduct_succ, ih, axisLayer_mul_partial]

/-- The two empty subsets at the endpoints are canonical. Selecting the final coordinate
of the product of the k layers gives exactly the matrix of the kth exterior power. -/
theorem axisProduct_eq_compound (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    Matrix.of (fun I T => axisProduct A k k 0 (Nat.add_zero k) (I, axisEmpty m) T) =
      compound k A := by
  ext I T
  rw [Matrix.of_apply, axisProduct_eq_partial, axisPartial_final]

end RSFBase

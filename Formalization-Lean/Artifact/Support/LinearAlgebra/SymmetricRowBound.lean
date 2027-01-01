import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Tactic.Positivity

/-! # Square-sum estimate from the absolute row sums of a symmetric matrix -/

namespace RSFBase
open Matrix
variable {I : Type*} [Fintype I] {A : ℤ}

theorem symmetric_row_bound (C : Matrix I I ℤ) (hs : ∀ i j, C i j = C j i)
    (ha : 0 ≤ A) (h : ∀ i, ∑ j, |C i j| ≤ A) (x : I → ℤ) :
    ∑ i, (C *ᵥ x) i ^ 2 ≤ A ^ 2 * ∑ j, x j ^ 2 := by
  have hr (i) : (C *ᵥ x) i ^ 2 ≤ A * ∑ j, |C i j| * x j ^ 2 := by
    rw [mulVec, dotProduct]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (by positivity))
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => abs_nonneg _)
      (fun j _ => by positivity) (fun j _ => ?_)
    rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
  refine (Finset.sum_le_sum (fun i _ => hr i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((Finset.sum_congr rfl (fun i _ => congrArg abs (hs i j))).trans_le (h j)) (sq_nonneg _)

theorem sum_abs_by_signs (v : I → ℤ)
    (h : ∀ x : I → ℤ, (∀ i, |x i| ≤ 1) → |v ⬝ᵥ x| ≤ A) : ∑ i, |v i| ≤ A := by
  have hb := h (fun i => (v i).sign) (fun i => by
    rcases Int.sign_trichotomy (v i) with ht | ht | ht <;> rw [ht] <;> decide)
  have he : v ⬝ᵥ (fun i => (v i).sign) = ∑ i, |v i| := by
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_comm, Int.sign_mul_self, Int.natCast_natAbs]
  exact he.symm.trans_le ((le_abs_self _).trans hb)

end RSFBase

import Artifact.Support.Analysis.CoeffNorm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! # Bounds for multiplication by a difference of variables -/

namespace RSFBase

open MvPolynomial

variable {ι : Type*}

/-- Coefficientwise Cauchy–Schwarz bounds the square of the norm of a sum. -/
theorem coeffNormSq_sum_le {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℂ) :
    coeffNormSq (∑ i ∈ s, f i) ≤ (s.card : ℝ) * ∑ i ∈ s, coeffNormSq (f i) := by
  classical
  let T := s.biUnion fun i => (f i).support
  calc
    _ = ∑ d ∈ T, ‖coeff d (∑ i ∈ s, f i)‖ ^ 2 := coeffNormSq_eq_sum _ support_sum
    _ ≤ ∑ d ∈ T, (s.card : ℝ) * ∑ i ∈ s, ‖coeff d (f i)‖ ^ 2 := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [coeff_sum]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        sq_sum_le_card_mul_sum_sq
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => (coeffNormSq_eq_sum _ ?_).symm
      exact fun _ hd => Finset.mem_biUnion.mpr ⟨i, hi, hd⟩

theorem coeffNormSq_sub_le (P Q : MvPolynomial ι ℂ) :
    coeffNormSq (P - Q) ≤ 2 * (coeffNormSq P + coeffNormSq Q) := by
  classical
  rw [coeffNormSq_eq_sum _ (support_sub ι P Q),
    coeffNormSq_eq_sum P (Finset.subset_union_left (s₂ := Q.support)),
    coeffNormSq_eq_sum Q (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_sub]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le

/-- Each of the two shifts preserves the coefficient norm. -/
theorem coeffNormSq_X_sub_X_mul_le (P : MvPolynomial ι ℂ) (i j : ι) :
    coeffNormSq ((X i - X j) * P) ≤ 4 * coeffNormSq P := by
  rw [sub_mul]
  refine (coeffNormSq_sub_le _ _).trans_eq ?_
  rw [coeffNormSq_X_mul, coeffNormSq_X_mul]
  ring

private theorem disjoint_support_X_pow_mul (P : MvPolynomial ι ℂ) {i j : ι} (hij : i ≠ j)
    {m : ℕ} (h : degreeOf i P < m) :
    Disjoint (X i ^ m * P).support (X j ^ m * P).support := by
  refine Finset.disjoint_left.mpr fun d hi hj => ?_
  have hlt := le_degreeOf_of_mem_support i hj
  rw [mul_comm, degreeOf_mul_X_pow_of_ne m hij] at hlt
  have hn : ¬ Finsupp.single i m ≤ d := mt Finsupp.single_le_iff.mp (hlt.trans_lt h).not_ge
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right hn] at hi
  exact hi rfl

/-- Summing m shifted copies of the first difference produces two disjoint
boundary copies of P. Either one of the degree bounds suffices. -/
theorem twice_coeffNormSq_le_X_sub_X_mul (P : MvPolynomial ι ℂ) {i j : ι} (hij : i ≠ j)
    {m : ℕ} (h : degreeOf i P < m ∨ degreeOf j P < m) :
    2 * coeffNormSq P ≤ (m : ℝ) ^ 2 * coeffNormSq ((X i - X j) * P) := by
  have hd : Disjoint (X i ^ m * P).support (X j ^ m * P).support := by
    rcases h with hi | hj
    · exact disjoint_support_X_pow_mul P hij hi
    · exact (disjoint_support_X_pow_mul P hij.symm hj).symm
  have hsum := coeffNormSq_sum_le (Finset.range m) (fun d =>
    X i ^ d * X j ^ (m - 1 - d) * ((X i - X j) * P))
  rw [← Finset.sum_mul, ← mul_assoc, geom_sum₂_mul, sub_mul,
    coeffNormSq_sub_of_disjoint hd, coeffNormSq_X_pow_mul, coeffNormSq_X_pow_mul,
    ← two_mul] at hsum
  simpa only [mul_assoc, coeffNormSq_X_pow_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sq] using hsum

/-- A single inverse difference costs at most m in Euclidean norm. -/
theorem coeffNormSq_le_X_sub_X_mul (P : MvPolynomial ι ℂ) {i j : ι} (hij : i ≠ j)
    {m : ℕ} (h : degreeOf i P < m ∨ degreeOf j P < m) :
    coeffNormSq P ≤ (m : ℝ) ^ 2 * coeffNormSq ((X i - X j) * P) := by
  refine le_trans ?_ (twice_coeffNormSq_le_X_sub_X_mul P hij h)
  rw [two_mul]
  exact le_add_of_nonneg_right (coeffNormSq_nonneg P)

end RSFBase

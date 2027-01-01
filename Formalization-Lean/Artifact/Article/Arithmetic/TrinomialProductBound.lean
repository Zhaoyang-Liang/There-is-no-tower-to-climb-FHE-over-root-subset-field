import Artifact.Article.Arithmetic.TrinomialReductionWeights
import Artifact.Support.Polynomial.GridReduceCoeff
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Absolute bounds on integer coefficients of the reduced product -/

namespace RSF
open MvPolynomial RSFBase
open scoped Polynomial

variable {m k : ℕ} {U : ℤ}
local notation "P" => MvPolynomial (Fin k) ℤ

/-- A fixed monomial translates the exponent box of Q. Within this box
the absolute weights contributing to an output sum to at most three in
each coordinate, hence at most three to the power k in all coordinates. -/
theorem abs_coeff_gridReduce_monomial_mul (hm : 2 ≤ m)
    (a d : Fin k →₀ ℕ) (ha : ∀ i, a i < m) (c : ℤ) (Q : P)
    (hQ : ∀ i, degreeOf i Q ≤ m - k) (hU : ∀ t, |coeff t Q| ≤ U) :
    |coeff d (gridReduce (intTrinomial m) (monomial a c * Q))| ≤ |c| * U * 3 ^ k := by
  let W := fun (i : Fin k) (j : Fin (m - k + 1)) =>
    |((Polynomial.X ^ (a i + j.val) : ℤ[X]) %ₘ intTrinomial m).coeff (d i)|
  have hW : (∑ t : Fin k → Fin (m - k + 1), ∏ i, W i (t i)) ≤ 3 ^ k := by
    rw [← Fintype.prod_sum (κ := fun _ => Fin (m - k + 1)) W]
    calc
      _ ≤ ∏ _i : Fin k, (3 : ℤ) := by
        refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) ?_
        intro i _
        have hk := Nat.zero_lt_of_lt i.isLt
        exact sum_abs_coeff_mod_intTrinomial hm (ha i) (by omega : m - k < m) (d i)
      _ = 3 ^ k := by simp
  rw [coeff_gridReduce_monomial_mul_box _ _ _ _ _ hQ]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hu : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  apply le_trans _ (mul_le_mul_of_nonneg_left hW (mul_nonneg (abs_nonneg c) hu))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [abs_mul, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU _) (abs_nonneg _))
    (Finset.prod_nonneg fun i _ => abs_nonneg _)

/-- A signed expansion with any finite indexing set. Repeated monomial
indices and zero coefficients are permitted. -/
theorem abs_coeff_gridReduce_sum_monomial_mul {ι : Type*} (hm : 2 ≤ m)
    (s : Finset ι) (a : ι → Fin k →₀ ℕ) (d : Fin k →₀ ℕ)
    (ha : ∀ z ∈ s, ∀ i, a z i < m) (c : ι → ℤ) (Q : P)
    (hQ : ∀ i, degreeOf i Q ≤ m - k) (hU : ∀ t, |coeff t Q| ≤ U) :
    |coeff d (gridReduce (intTrinomial m) ((∑ z ∈ s, monomial (a z) (c z)) * Q))| ≤
      (∑ z ∈ s, |c z|) * U * 3 ^ k := by
  rw [Finset.sum_mul, gridReduce_sum, coeff_sum, Finset.sum_mul, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz =>
    abs_coeff_gridReduce_monomial_mul hm (a z) d (ha z hz) (c z) Q hQ hU)

end RSF

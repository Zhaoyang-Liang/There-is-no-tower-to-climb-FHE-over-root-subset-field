import Artifact.Support.Analysis.CoeffL1
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Int

/-! # The maximum coefficient under an integral change of basis -/

namespace RSFBase
open MvPolynomial Matrix Set

variable {ι : Type*} {m k : ℕ} {B : ℝ}

/-- Bound the coefficient of a product by the absolute coefficient sum of
one factor and a uniform coefficient bound for the other factor. -/
theorem norm_coeff_mul_le_coeffL1 (P Q : MvPolynomial ι ℤ)
    (hQ : ∀ d, ‖coeff d Q‖ ≤ B) (d : ι →₀ ℕ) :
    ‖coeff d (P * Q)‖ ≤ (coeffL1 P : ℝ) * B := by
  classical
  have hB := (norm_nonneg _).trans (hQ 0)
  conv_lhs => rw [P.as_sum, Finset.sum_mul, coeff_sum]
  rw [coeffL1, Int.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [coeff_monomial_mul', Int.cast_abs]
  split
  · refine (norm_mul_le _ _).trans ?_
    rw [Int.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hQ _) (abs_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (abs_nonneg _) hB

/-- The coordinates in the Schur basis grow by at most k! in maximum norm.
Different input monomials have disjoint exponent orbits. -/
theorem norm_change_le_factorial (h : k ≤ m) (u v : powersetCard (Fin m) k → ℤ)
    (hpoly : (vandermonde (X : Fin k → MvPolynomial (Fin k) ℤ)).det *
      monomialCombination h u = alternantCombination h v) :
    ‖v‖ ≤ (k.factorial : ℝ) * ‖u‖ := by
  have hu (d : Fin k →₀ ℕ) : ‖coeff d (monomialCombination h u)‖ ≤ ‖u‖ := by
    by_cases hd : d ∈ (monomialCombination h u).support
    · obtain ⟨J, _, hJ⟩ := (mem_support_monomialCombination_iff h u d).mp hd
      rw [coeff_monomialCombination h u J hJ]
      exact norm_le_pi_norm u J
    · rw [notMem_support_iff.mp hd, norm_zero]
      exact norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro J
  rw [← coeff_alternantCombination_sorted h v J, ← hpoly]
  refine (norm_coeff_mul_le_coeffL1 _ _ hu _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact_mod_cast coeffL1_vandermonde_le k

end RSFBase

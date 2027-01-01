import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.Analysis.AlternantCoeff
import Artifact.Support.Analysis.VandermondeCoeff
import Artifact.Support.LinearAlgebra.RowOperator

/-! # Euclidean operator bounds for the change from monomial to Schur coordinates -/

namespace RSFBase

open Matrix MvPolynomial Set
open scoped Matrix.Norms.L2Operator

/-- A nonempty invertible integral matrix has an entry of absolute value at least one. -/
theorem one_le_l2_opNorm_of_int_isUnit {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι 𝕜) (hA : IsUnit A.det)
    (hint : ∀ i j, ∃ z : ℤ, A i j = z) : 1 ≤ ‖A‖ := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hc := linearIndependent_cols_of_isUnit ((isUnit_iff_isUnit_det A).mpr hA)
  exact one_le_l2_opNorm_of_int_column A j (hc.ne_zero j) (fun i => hint i j)

variable {k m : ℕ} (h : k ≤ m)
  (R : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℂ)
  (hR : IsUnit R.det)

include hR

/-- Both estimates use the same coefficient identity. The factorial in the
forward estimate cancels because each alternant has exactly k! terms. -/
theorem changeNorm_bounds (hpoly : ∀ u,
    (vandermonde (X : Fin k → MvPolynomial (Fin k) ℂ)).det * monomialCombination h u =
      alternantCombination h (R *ᵥ u)) :
    ‖R‖ ≤ (2 : ℝ) ^ k.choose 2 ∧
      ‖R⁻¹‖ ≤ Real.sqrt k.factorial * (m : ℝ) ^ k.choose 2 := by
  constructor
  · apply (l2_opNorm_le_iff_sum_sq R (by positivity)).mpr
    intro u
    have hu := coeffNormSq_det_vandermonde_mul_le (monomialCombination h u)
    rw [hpoly u, coeffNormSq_alternantCombination] at hu
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.factorial_pos k) : (0 : ℝ) < _)
    refine hu.trans ?_
    rw [pow_right_comm (2 : ℝ) _ 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_left_comm (k.factorial : ℝ)]
    exact mul_le_mul_of_nonneg_left (coeffNormSq_monomialCombination_le h u) (by positivity)
  · apply (l2_opNorm_le_iff_sum_sq R⁻¹ (by positivity)).mpr
    intro u
    have hu := coeffNormSq_le_det_vandermonde_mul h (monomialCombination h (R⁻¹ *ᵥ u))
      (degreeOf_monomialCombination_le h _)
    rw [hpoly, mulVec_mulVec, mul_nonsing_inv R hR, one_mulVec,
      coeffNormSq_alternantCombination] at hu
    rw [mul_pow, Real.sq_sqrt (by positivity), pow_right_comm (m : ℝ) _ 2,
      mul_comm (k.factorial : ℝ), mul_assoc]
    exact (le_coeffNormSq_monomialCombination h _).trans hu

include h


/-- The zero exponent tuple provides an index even in the empty-variable case. -/
theorem one_le_changeNorm (hint : ∀ i j, ∃ z : ℤ, R i j = z) : 1 ≤ ‖R‖ := by
  let : Nonempty (powersetCard (Fin m) k) :=
    ⟨tupleSubsetEquiv h ⟨fun _ => 0, monotone_const⟩⟩
  exact one_le_l2_opNorm_of_int_isUnit R hR hint

end RSFBase

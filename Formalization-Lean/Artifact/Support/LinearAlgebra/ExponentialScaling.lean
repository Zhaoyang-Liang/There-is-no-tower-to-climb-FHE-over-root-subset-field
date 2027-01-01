import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Operator norm of a matrix with an exponential entry factor

A separable exponent expands into a sum of diagonal scalings. Bounding
each scaling in the Euclidean operator norm gives a dimension-free bound.
-/

namespace RSFBase
open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The entrywise multiplier exp(zᵢ xⱼ) has an operator-norm convergent
series with diagonal powers on each side of the original matrix. -/
theorem hasSum_diagonal_exp_mul (F : Matrix ι κ ℂ) (z : ι → ℂ) (x : κ → ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) •
      (diagonal z ^ n * F * diagonal x ^ n))
      (Matrix.of (fun i j => F i j * Complex.exp (z i * x j))) := by
  apply Pi.hasSum.mpr
  intro i
  apply Pi.hasSum.mpr
  intro j
  have hs := (NormedSpace.expSeries_div_hasSum_exp (z i * x j)).mul_left (F i j)
  rw [← Complex.exp_eq_exp_ℂ] at hs
  refine hs.congr_fun fun n => ?_
  simp only [Matrix.smul_apply, Matrix.diagonal_pow, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.pow_apply, smul_eq_mul, mul_pow, div_eq_mul_inv]
  ac_rfl

/-- Multiplying each entry Fᵢⱼ by exp(zᵢ xⱼ), with |zᵢ| ≤ C and |xⱼ| ≤ 1,
increases the Euclidean operator norm by at most a factor of exp(C). -/
theorem l2_opNorm_exp_mul_le (F : Matrix ι κ ℂ) (z : ι → ℂ) (x : κ → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hz : ∀ i, ‖z i‖ ≤ C) (hx : ∀ j, ‖x j‖ ≤ 1) :
    ‖Matrix.of (fun i j => F i j * Complex.exp (z i * x j))‖ ≤ ‖F‖ * Real.exp C := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp C).mul_left ‖F‖
  rw [← Real.exp_eq_exp_ℝ] at hs
  refine (hasSum_diagonal_exp_mul F z x).norm_le_of_bounded hs fun n => ?_
  have hz' : ‖diagonal z ^ n‖ ≤ C ^ n := by
    rw [Matrix.diagonal_pow, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (pow_nonneg hC n)).mpr
    intro i
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz i) n
  have hx' : ‖diagonal x ^ n‖ ≤ 1 := by
    rw [Matrix.diagonal_pow, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx j)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ((C ^ n * ‖F‖) * 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Matrix.l2_opNorm_mul _ _).trans
      exact mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right hz' (norm_nonneg _))) hx' (norm_nonneg _)
        (mul_nonneg (pow_nonneg hC _) (norm_nonneg _))
    _ = _ := by rw [mul_one, div_eq_mul_inv]; ac_rfl

end RSFBase

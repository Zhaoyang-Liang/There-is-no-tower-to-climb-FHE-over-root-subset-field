import Artifact.Support.NoiseAnalysis.PlaneProxy
import Artifact.Article.Bootstrap.Effective

/-! # Largest directional proxy of a real Schur error (U35) -/

noncomputable section
namespace RSF
open RSFBase NoiseAnalysis Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem isotropic_largest (a : I → ℂ) (v : ℝ) (hv : 0 ≤ v) :
    (planeProxy a (diagonal fun _ => v)).largest = v * ‖realRowOperator a‖^2 := by
  let S := diagonal (fun _ : I => v)
  let H := planeProxy a S
  have ht : H.xx + H.yy = v * ∑ i, ‖a i‖ ^ 2 := by
    rw [← rowQuadratic_diag, rowQuadratic_parts]
    rfl
  have hg : H.gap = (v : ℂ) * ∑ i, a i ^ 2 := by
    apply Complex.ext
    · change quad S (fun i => (a i).re) - quad S (fun i => (a i).im) = _
      simp only [S, quad, dotProduct, mulVec_diagonal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [sq, Complex.mul_re]; ring
    · change 2 * ((fun i => (a i).re) ⬝ᵥ S *ᵥ fun i => (a i).im) = _
      simp only [S, dotProduct, mulVec_diagonal, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [sq, Complex.mul_im]; ring
  change (H.xx + H.yy + ‖H.gap‖) / 2 = _
  rw [ht, hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv, norm_realRowOperator_sq]
  ring

omit [DecidableEq I] in
theorem realRow_scaled (a : I → ℂ) (b : ℂ) :
    ‖realRowOperator (b • a)‖ ^ 2 = ‖b‖ ^ 2 * ‖realRowOperator a‖ ^ 2 := by
  rw [norm_realRowOperator_sq, norm_realRowOperator_sq]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, norm_pow]
  ring

theorem schur_directional (s : I → ℂ) (b : ℂ) (σ : ℝ) :
    (planeProxy (b • s) (diagonal fun _ => σ^2)).largest =
      σ^2 * ‖b‖^2 * ‖realRowOperator s‖^2 := by
  rw [isotropic_largest _ _ (sq_nonneg _), realRow_scaled, mul_assoc]

end RSF

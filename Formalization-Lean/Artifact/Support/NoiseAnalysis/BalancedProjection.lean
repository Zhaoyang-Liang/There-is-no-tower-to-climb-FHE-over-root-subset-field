import Artifact.Support.NoiseAnalysis.Moments
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Balanced real projections of a complex linear form

Rotate a single output, not the random inputs. No matrix inverse, square
root of a matrix, or nonsingularity assumption is needed.
-/

noncomputable section
namespace RSFBase.NoiseAnalysis
open Matrix
open scoped ComplexConjugate

variable {I : Type*} [Fintype I]

def quad (S : Matrix I I ℝ) (u : I → ℝ) : ℝ := u ⬝ᵥ S *ᵥ u

theorem quad_nonneg {S : Matrix I I ℝ} (hS : S.PosSemidef) (u : I → ℝ) :
    0 ≤ quad S u := by
  simpa [quad] using hS.dotProduct_mulVec_nonneg u

theorem quad_sum (S : Matrix I I ℝ) (u : I → ℝ) :
    quad S u = ∑ j, ∑ i, u i * S i j * u j := by
  rw [Finset.sum_comm]
  simp [quad, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem rowQuadratic_parts (a : I → ℂ) (S : Matrix I I ℝ) :
    rowQuadratic a S = quad S (fun i => (a i).re) + quad S (fun i => (a i).im) := by
  unfold rowQuadratic
  rw [quad_sum, quad_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  simp [Complex.mul_re, Complex.mul_im]

theorem rowQuadratic_nonneg (a : I → ℂ) {S : Matrix I I ℝ} (h : S.PosSemidef) :
    0 ≤ rowQuadratic a S := by
  rw [rowQuadratic_parts]
  exact add_nonneg (quad_nonneg h _) (quad_nonneg h _)

/-- For a symmetric matrix, taking the real part loses nothing. -/
theorem rowQuadratic_eq (a : I → ℂ) {S : Matrix I I ℝ} (hs : S.IsSymm) :
    (rowQuadratic a S : ℂ) = ∑ j, ∑ i, a i * (S i j : ℂ) * conj (a j) := by
  unfold rowQuadratic
  simp_rw [← Complex.re_sum]
  apply Complex.conj_eq_iff_re.mp
  simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [hs.apply]; ring

private def pseudo (a : I → ℂ) (S : Matrix I I ℝ) : ℂ :=
  ∑ j, ∑ i, a i * (S i j : ℂ) * a j

private theorem pseudo_re (a : I → ℂ) (S : Matrix I I ℝ) :
    (pseudo a S).re = quad S (fun i => (a i).re) - quad S (fun i => (a i).im) := by
  simp [pseudo, quad_sum, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    Finset.sum_sub_distrib]

private theorem unit_phase (z : ℂ) : ∃ v : ℂ, ‖v‖ = 1 ∧ (v ^ 2 * z).re = 0 := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.I * (‖z‖ : ℂ) / z) (by decide : 0 < 2)
  refine ⟨v, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow, hv, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz), one_pow]
  · rw [hv, div_mul_cancel₀ _ hz]
    simp

theorem balanced_projection (a : I → ℂ) (S : Matrix I I ℝ) :
    ∃ b : I → ℂ, (∀ x, ‖project b x‖ = ‖project a x‖) ∧
      quad S (fun i => (b i).re) = rowQuadratic a S / 2 ∧
      quad S (fun i => (b i).im) = rowQuadratic a S / 2 := by
  obtain ⟨v, hv, hz⟩ := unit_phase (pseudo a S)
  let b := fun i => v * a i
  have hp : pseudo b S = v ^ 2 * pseudo a S := by
    simp only [pseudo, b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [← hp, pseudo_re] at hz
  have hq : rowQuadratic b S = rowQuadratic a S := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hu : v * conj v = 1 := by rw [Complex.mul_conj', hv, Complex.ofReal_one, one_pow]
    dsimp only [b]
    rw [map_mul, show v * a i * (S i j : ℂ) * (conj v * conj (a j)) =
      v * conj v * (a i * (S i j : ℂ) * conj (a j)) by ring, hu, one_mul]
  rw [rowQuadratic_parts] at hq
  refine ⟨b, fun x => ?_, by linarith, by linarith⟩
  have he : project b x = v * project a x := by simp [project, b, Finset.mul_sum, mul_assoc]
  rw [he, norm_mul, hv, one_mul]

theorem project_re (a : I → ℂ) (x : I → ℝ) :
    (project a x).re = (fun i => (a i).re) ⬝ᵥ x := by
  simp [project, dotProduct, Complex.re_sum, Complex.mul_re]

theorem project_im (a : I → ℂ) (x : I → ℝ) :
    (project a x).im = (fun i => (a i).im) ⬝ᵥ x := by
  simp [project, dotProduct, Complex.im_sum, Complex.mul_im]

end RSFBase.NoiseAnalysis

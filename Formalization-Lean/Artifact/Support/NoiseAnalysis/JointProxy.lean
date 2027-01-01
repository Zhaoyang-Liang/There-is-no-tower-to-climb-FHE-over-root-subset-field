import Artifact.Support.NoiseAnalysis.BalancedProjection

/-! # Combining stage maps by congruence of a joint proxy bound -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open Matrix
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem proxy_congruence (A : Matrix I J ℝ) (Z : Matrix J K ℝ)
    {S : Matrix K K ℝ} {B : Matrix J J ℝ} (h : (B - Z * S * Zᵀ).PosSemidef) :
    (A * B * Aᵀ - (A * Z) * S * (A * Z)ᵀ).PosSemidef := by
  have ht := h.mul_mul_conjTranspose_same A
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    transpose_mul, Matrix.mul_assoc] using ht

variable [DecidableEq I]

/-- Combine stages at a given index. Correlations of the stacked input
are accounted for by a single matrix domination hypothesis. -/
def stageMix (w : I → J → ℝ) : Matrix I (J × I) ℝ :=
  Matrix.of fun i p => if p.2 = i then w i p.1 else 0

omit [Fintype K] in
theorem stageMix_apply (w : I → J → ℝ) (Z : Matrix (J × I) K ℝ) (i : I) (k : K) :
    (stageMix w * Z) i k = ∑ j, w i j * Z (j,i) k := by
  simp [mul_apply, stageMix, Fintype.sum_prod_type, ite_mul]

theorem stageMix_diagonal [DecidableEq J] (w : I → J → ℝ) (v : J → ℝ) :
    stageMix w * diagonal (fun p => v p.1) * (stageMix w)ᵀ =
      diagonal (fun i => ∑ j, v j * (w i j)^2) := by
  ext i k
  rw [mul_apply, Fintype.sum_prod_type, diagonal_apply]
  simp only [mul_diagonal, transpose_apply, stageMix, of_apply, ite_mul, zero_mul]
  by_cases h : i = k
  · subst k
    simp
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp [h]

theorem stageMix_bound [DecidableEq J] (w : I → J → ℝ) (v : J → ℝ)
    (Z : Matrix (J × I) K ℝ) {S : Matrix K K ℝ}
    (h : (diagonal (fun p : J × I => v p.1) - Z * S * Zᵀ).PosSemidef) :
    (diagonal (fun i => ∑ j, v j * (w i j)^2) -
      (stageMix w * Z) * S * (stageMix w * Z)ᵀ).PosSemidef := by
  rw [← stageMix_diagonal]
  exact proxy_congruence _ _ h

end RSFBase.NoiseAnalysis

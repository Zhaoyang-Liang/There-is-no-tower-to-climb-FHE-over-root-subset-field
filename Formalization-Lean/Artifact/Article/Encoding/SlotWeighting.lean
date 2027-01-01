import Artifact.Support.LinearAlgebra.PairedInterpolation
import Artifact.Support.LinearAlgebra.RealRowOperator
import Artifact.Support.LinearAlgebra.RealEuclidean
import Artifact.Support.NoiseAnalysis.Moments

/-! # Entry and exit weighting for complex and real coefficient errors -/

noncomputable section
namespace RSF
open RSFBase NoiseAnalysis Matrix WithLp

variable {I K : Type*} [Fintype I]

theorem weight_identity (a b u z d : ℂ) :
    b * (a * u + z) + d - u = (a * b - 1) * u + b * z + d := by ring

theorem weight_bound (a b u z d : ℂ) {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖b * (a * u + z) + d - u‖ ≤ ‖a * b - 1‖ * ‖u‖ + ‖b‖ * r + ‖d‖ := by
  rw [weight_identity]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
  rw [norm_mul, norm_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

theorem slotwise_gain [DecidableEq I] (S : Matrix I I ℂ) (hS : IsUnit S.det)
    (u a b d e : I → ℂ) (k : I) :
    let x₀ := S⁻¹ *ᵥ (a * u)
    let g := 1 / b k
    ‖b k * (S *ᵥ (x₀ + e)) k + d k - u k‖ ≤
      ‖a k * b k - 1‖ * ‖u k‖ + √(∑ i, ‖S k i‖ ^ 2) / ‖g‖ * √(∑ i, ‖e i‖ ^ 2) + ‖d k‖ := by
  intro x₀ g
  have hx : S *ᵥ x₀ = a * u := by
    rw [show x₀ = S⁻¹ *ᵥ (a * u) from rfl, mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec]
  rw [mulVec_add, hx, Pi.add_apply, Pi.mul_apply]
  refine (weight_bound _ _ _ _ _ (norm_mulVec_le_row_sqrt S e k)).trans_eq ?_
  simp only [g, one_div, norm_inv, div_inv_eq_mul]
  ring

theorem real_project_le (s : I → ℂ) (x : I → ℝ) :
    ‖project s x‖ ≤ ‖realRowOperator s‖ * l2 x :=
  (realRowOperator s).le_opNorm (toLp 2 x)

theorem realRowOperator_le (s : I → ℂ) : ‖realRowOperator s‖ ≤ √(∑ i, ‖s i‖ ^ 2) := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  rw [norm_realRowOperator_sq]
  have h := norm_sum_le Finset.univ (fun i => s i ^ 2)
  simp only [norm_pow] at h
  linarith

theorem project_sub (s : I → ℂ) (x y : I → ℝ) :
    project s (x - y) = project s x - project s y := by
  simp [project, mul_sub, Finset.sum_sub_distrib]

theorem slotwise_real (s : I → ℂ) (x₀ xhat : I → ℝ) (u a b d : ℂ)
    (he : project s x₀ = a * u) {E : ℝ} (hx : l2 (xhat - x₀) ≤ E) :
    ‖b * project s xhat + d - u‖ ≤
      ‖a * b - 1‖ * ‖u‖ + ‖b‖ * ‖realRowOperator s‖ * E + ‖d‖ := by
  have h : project s xhat = a * u + project s (xhat - x₀) := by
    rw [project_sub, he, add_sub_cancel]
  rw [h, mul_assoc ‖b‖]
  exact weight_bound _ _ _ _ _ ((real_project_le s _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))

theorem all_slot_real (D : Finset K) (hD : D.Nonempty) (S : Matrix K I ℂ)
    (x₀ xhat : I → ℝ) (u a b d : K → ℂ)
    (he : ∀ k ∈ D, project (S k) x₀ = a k * u k)
    {E Ed : ℝ} (hx : l2 (xhat - x₀) ≤ E) (hd : ∀ k ∈ D, ‖d k‖ ≤ Ed) :
    D.sup' hD (fun k => ‖b k * project (S k) xhat + d k - u k‖) ≤
      D.sup' hD (fun k => ‖a k * b k - 1‖ * ‖u k‖ + ‖b k‖ * ‖realRowOperator (S k)‖ * E) +
      Ed := by
  apply (Finset.sup'_le_iff _ _).mpr
  intro k hk
  exact (slotwise_real (S k) x₀ xhat (u k) (a k) (b k) (d k) (he k hk) hx).trans
    (add_le_add (Finset.le_sup' (fun j =>
      ‖a j * b j - 1‖ * ‖u j‖ + ‖b j‖ * ‖realRowOperator (S j)‖ * E) hk) (hd k hk))

end RSF

import Artifact.Support.NoiseAnalysis.Basic

/-! # Pointwise error bounds without distributional assumptions -/

namespace RSFBase.NoiseAnalysis
open Matrix

theorem ApproxOn.norm_le {Ω E : Type*} [NormedAddCommGroup E]
    {G : Set Ω} {e L : Ω → E} {d t : ℝ} (h : ApproxOn G e L d)
    {ω : Ω} (hG : ω ∈ G) (hL : ‖L ω‖ ≤ t) : ‖e ω‖ ≤ t + d :=
  (norm_le_norm_sub_add (e ω) (L ω)).trans ((add_le_add (h ω hG) hL).trans_eq (add_comm _ _))

variable {I J R : Type*} [Fintype I] [NormedRing R]

theorem row_le (M : Matrix J I R) (x : I → R) (j : J) {u : I → ℝ}
    (hx : ∀ i, ‖x i‖ ≤ u i) : ‖(M *ᵥ x) j‖ ≤ ∑ i, ‖M j i‖ * u i :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)))

theorem layer_le (A M : Matrix J I R) (e x : I → R) (n : J → R) (j : J)
    {u : I → ℝ} {v : ℝ} (he : ∀ i, ‖e i‖ ≤ u i) (hn : ‖n j‖ ≤ v) :
    ‖(M *ᵥ e + ((M - A) *ᵥ x + n)) j‖ ≤
      (∑ i, ‖M j i‖ * u i) + (∑ i, ‖M j i - A j i‖ * ‖x i‖) + v := by
  rw [← add_assoc, Pi.add_apply, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (row_le M e j he) (row_le (M - A) x j fun _ => le_rfl))) hn)

end RSFBase.NoiseAnalysis

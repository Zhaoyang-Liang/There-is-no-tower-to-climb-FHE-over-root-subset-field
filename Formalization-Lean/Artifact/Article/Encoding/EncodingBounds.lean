import Artifact.Article.Encoding.Encoding
import Artifact.Support.NoiseAnalysis.Deterministic
import Artifact.Support.HomomorphicEncryption.SlotRoundingBounds

/-! # Interpolation and fresh phase errors (U17, U18) -/

namespace RSF
open RSFBase NoiseAnalysis HomomorphicEncryption Matrix Set
open scoped ComplexConjugate

theorem interpolation_error {k m : ℕ} (h : k ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) (hc : ∀ i, conj (v i) = v i.rev)
    (y : powersetCard (Fin m) k → ℂ)
    (hy : ∀ T, conj (y T) = y (powersetCard.map k Fin.revPerm.toEmbedding T))
    (e : powersetCard (Fin m) k → ℝ) (Δ : ℝ) (hΔ : 0 < Δ) (T : powersetCard (Fin m) k) :
    let M := monomialMatrix h v
    let u := M⁻¹ *ᵥ y
    let μ := fun i => (roundTiesToEven (Δ * ((u i).re + e i)) : ℂ)
    ‖(M *ᵥ μ) T / Δ - y T‖ ≤ ‖(M *ᵥ (fun i => (e i : ℂ))) T‖ + (∑ i, ‖M T i‖) / (2 * Δ) := by
  intro M u μ
  let z := u + fun i => (e i : ℂ)
  let d := μ - (Δ : ℂ) • z
  have hz (i) : (z i).im = 0 := by
    simp [z, u, M, (monomialMatrix_inverse_real_iff h hv hc y).mpr hy]
  have hd (i) : ‖d i‖ ≤ 1 / 2 := by
    simpa only [d, μ, z, Pi.add_apply, Complex.add_re, Complex.ofReal_re, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] using
      norm_sub_scaled_real_le_half roundTiesToEven abs_sub_roundTiesToEven Δ (hz i)
  have hb := row_le M d T hd
  rw [← Finset.sum_mul] at hb
  have hid : M *ᵥ u = y := by
    rw [show u = M⁻¹ *ᵥ y from rfl, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_monomialMatrix h hv),
      one_mulVec]
  have he : (M *ᵥ μ) T / Δ - y T =
      (M *ᵥ fun i => (e i : ℂ)) T + (M *ᵥ d) T / Δ := by
    have hμ : μ = d + (Δ : ℂ) • z := (sub_add_cancel _ _).symm
    rw [hμ, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hΔ.ne')]
    simp only [z, mulVec_add, hid, Pi.add_apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  exact (div_le_div_of_nonneg_right hb hΔ.le).trans_eq (by ring)

theorem bounded_fresh_error {R I : Type*} [CommRing R] [Fintype I] (b : Module.Basis I ℤ R)
    (σ : R →+* ℂ) (s e u ξ₀ ξ₁ : R) {Bu Be : ℝ}
    (hu : ∀ i, |(b.repr u i : ℝ)| ≤ Bu) (h₀ : ∀ i, |(b.repr ξ₀ i : ℝ)| ≤ Be)
    (h₁ : ∀ i, |(b.repr ξ₁ i : ℝ)| ≤ Be) :
    ‖σ (e * u + ξ₀ + ξ₁ * s)‖ ≤ slotRowL1 b σ * (Bu * ‖σ e‖ + Be * (1 + ‖σ s‖)) := by
  simp only [map_add, map_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_eval_le_slotRowL1 b σ u hu) (norm_nonneg _))) (norm_eval_le_slotRowL1 b σ ξ₀ h₀)))
    (mul_le_mul_of_nonneg_right (norm_eval_le_slotRowL1 b σ ξ₁ h₁) (norm_nonneg _))).trans_eq ?_
  ring

end RSF

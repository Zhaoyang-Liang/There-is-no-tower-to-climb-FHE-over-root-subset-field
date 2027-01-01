import Artifact.Support.NoiseAnalysis.RoundingCube
import Artifact.Support.Analysis.RoundingStability
import Artifact.Article.Encoding.Encoding
import Artifact.Article.Bases.SchurConjugation

/-! # Realizing the whole closed rounding cube at full packing -/

noncomputable section
namespace RSF
open RSFBase RSFBase.NoiseAnalysis Set Matrix
open scoped ComplexConjugate

theorem round_in_half {x : ℝ} (hx : |x| ≤ 1/2) : roundTiesToEven x = 0 := by
  rcases lt_or_eq_of_le hx with h | h
  · exact roundTiesToEven_eq_of_lt_half (by simpa using h)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp h with h | h
  · simpa [h] using roundTiesToEven_half 0
  · have he : x = ((-1:ℤ) : ℝ) + 1/2 := by push_cast; linarith
    rw [he, roundTiesToEven_half]
    norm_num

variable {I : Type*} [Fintype I] [DecidableEq I]

def realizes (A : Matrix I I ℂ) (σ : I → I) (Δ : ℝ) (d : I → ℝ) : Prop :=
  ∃ y : I → ℂ, (∀ i, conj (y i) = y (σ i)) ∧
    ∀ i, let t := Δ * ((A⁻¹ *ᵥ y) i).re
         (roundTiesToEven t : ℝ) - t = d i

theorem realize_full {A : Matrix I I ℂ} (hA : IsUnit A.det) {σ : I → I}
    (hc : ∀ i j, conj (A i j) = A (σ i) j) {Δ : ℝ} (hΔ : 0 < Δ)
    {d : I → ℝ} (hd : d ∈ halfCube I) : realizes A σ Δ d := by
  let z := fun i => ((-d i / Δ : ℝ):ℂ)
  refine ⟨A *ᵥ z, fun i => ?_, fun i => ?_⟩
  · simp only [mulVec, dotProduct, map_sum, map_mul, hc, z, Complex.conj_ofReal]
  · rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
    have he : Δ * (z i).re = -d i := by
      unfold z
      rw [Complex.ofReal_re]
      field_simp
    simp only [he, round_in_half (show |-d i| ≤ 1/2 by rw [abs_neg]; exact mem_halfCube.mp hd i),
      Int.cast_zero, zero_sub, neg_neg]

theorem full_rounding {m k : ℕ} (h : k ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) (hc : ∀ i, conj (v i) = v i.rev)
    {Δ : ℝ} (hΔ : 0 < Δ) {d : powersetCard (Fin m) k → ℝ}
    (hd : d ∈ halfCube _) :
    realizes (monomialMatrix h v) (subsetConjugation k Fin.revPerm) Δ d ∧
    realizes (schurMatrix h v) (subsetConjugation k Fin.revPerm) Δ d :=
  ⟨realize_full (isUnit_det_monomialMatrix h hv) (conj_monomialMatrix h hv hc) hΔ hd,
    realize_full (isUnit_det_schurMatrix h hv) (conj_schurMatrix h hc) hΔ hd⟩

end RSF

import Artifact.Support.Analysis.MonomialRowSum
import Artifact.Article.Bases.IntegralEvaluation
import Artifact.Article.Fields.Trinomial

/-! # Deterministic slot error from rounding monomial coordinates -/

namespace RSF

open RSFBase Set Matrix

variable {m k : ℕ}

/-- The radial estimate needed for rounding does not require even degree. -/
theorem root_norm_pow_pred_le_three (hm : 1 ≤ m) {z : ℂ} (hz : z ^ m - z + 2 = 0) :
    ‖z‖ ^ (m - 1) ≤ 3 := by
  have h₁ := norm_root_gt_one hz
  apply le_of_mul_le_mul_right _ (show 0 < ‖z‖ by linarith)
  have he : z ^ m = z - 2 := by linear_combination hz
  rw [← pow_succ, Nat.sub_add_cancel hm, ← norm_pow, he]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_two]
  linarith

variable (h : k ≤ m) (hk : 1 ≤ k) {v : Fin m → ℂ} (hr : ∀ i, v i ^ m - v i + 2 = 0)

include hk hr

/-- The row estimate is uniform in the selected roots. -/
theorem monomialMatrix_sum_norm_le (T : powersetCard (Fin m) k) :
    (∑ J, ‖monomialMatrix h v T J‖) ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (m.choose k : ℝ) := by
  let _ := Fintype.ofEquiv _ (tupleSubsetEquiv h).symm
  let x := selectedValues v T
  have h₁ (i : Fin k) : 1 ≤ ‖x i‖ := (norm_root_gt_one (hr _)).le
  have h₃ (i : Fin k) : ‖x i‖ ^ (m - k) ≤ 3 :=
    (pow_le_pow_right₀ (h₁ i) (Nat.sub_le_sub_left hk m)).trans
      (root_norm_pow_pred_le_three (hk.trans h) (hr _))
  have he : (∑ J, ‖monomialMatrix h v T J‖) =
      ∑ a : RectTuple k m, ‖monomialSymmValue (fun i => (a i).val) x‖ :=
    Equiv.sum_comp (tupleSubsetEquiv h).symm
      (fun a => ‖monomialSymmValue (fun i => (a i).val) x‖)
  rw [he]
  exact sum_norm_monomialSymmValue_le_of_pow h x h₁ h₃

variable (d : powersetCard (Fin m) k → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1 / 2)
  (T : powersetCard (Fin m) k)

include hd

/-- Only the componentwise half-unit bound is used. -/
theorem slot_rounding_le :
    ‖(monomialMatrix h v *ᵥ d) T‖ ≤
      (2 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (m.choose k : ℝ) := by
  calc
    _ ≤ ∑ J, ‖monomialMatrix h v T J * d J‖ := norm_sum_le _ _
    _ ≤ ∑ J, ‖monomialMatrix h v T J‖ * (1 / 2) := by
      refine Finset.sum_le_sum fun J _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hd J) (norm_nonneg _)
    _ = (∑ J, ‖monomialMatrix h v T J‖) * (1 / 2) := (Finset.sum_mul ..).symm
    _ ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ) * (m.choose k : ℝ)) * (1 / 2) :=
      mul_le_mul_of_nonneg_right (monomialMatrix_sum_norm_le h hk hr T) (by norm_num)
    _ = _ := by
      rw [show (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hk]]
      ring

/-- The paper's normalized estimate for a positive decoding scale. -/
theorem slot_rounding_div_le {Δ : ℝ} (hΔ : 0 < Δ) :
    ‖(monomialMatrix h v *ᵥ d) T‖ / Δ ≤
      (2 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (m.choose k : ℝ) / Δ :=
  div_le_div_of_nonneg_right (slot_rounding_le h hk hr d hd T) hΔ.le

/-- Equivalent form when the division is performed in the complex slot. -/
theorem slot_rounding_norm_div_le {Δ : ℝ} (hΔ : 0 < Δ) :
    ‖(monomialMatrix h v *ᵥ d) T / (Δ : ℂ)‖ ≤
      (2 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (m.choose k : ℝ) / Δ := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
  exact slot_rounding_div_le h hk hr d hd T hΔ

end RSF

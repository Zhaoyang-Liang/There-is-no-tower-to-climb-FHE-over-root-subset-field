import Artifact.Article.Bases.RowNorms
import Artifact.Article.Encoding.FullRounding
import Artifact.Support.LinearAlgebra.WeightedHadamard

/-! # Explicit two-sided bounds for worst-case rounding in both bases -/

noncomputable section
namespace RSF.Sensitivity
open RSFBase RSFBase.NoiseAnalysis Set Matrix
open scoped Real

variable {k m : ℕ} {v : Fin m → ℂ}

def monoC (k : ℕ) := (k.factorial:ℝ) * 4^k
def schurC (k : ℕ) := 4^k * √((k:ℝ)^k)
def monoL (k : ℕ) := (√(k.factorial:ℝ))⁻¹
def schurL (k : ℕ) := ((10:ℝ)^k)⁻¹

theorem monoC_pos (k : ℕ) : 0 < monoC k := by unfold monoC; positivity
theorem schurC_pos (k : ℕ) : 0 < schurC k := by
  cases k with
  | zero => simp [schurC]
  | succ k => unfold schurC; positivity

theorem monoL_pos (k : ℕ) : 0 < monoL k := by unfold monoL; positivity
theorem schurL_pos (k : ℕ) : 0 < schurL k := by unfold schurL; positivity

def localDet (v : Fin m → ℂ) (T : powersetCard (Fin m) k) :=
  ‖(vandermonde (selectedValues v T)).det‖

theorem localDet_pos (hv : Function.Injective v) (T : powersetCard (Fin m) k) :
    0 < localDet v T := norm_pos_iff.mpr (selected_vandermonde_ne_zero hv T)

theorem mono_entry (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (T U : powersetCard (Fin m) k) :
    ‖monomialMatrix h v T U‖ ≤ monoC k := by
  apply norm_monomialSymmValue_le ((tupleSubsetEquiv h).symm U) (selectedValues v T)
    (B := 4) (by norm_num)
  intro i j
  have hx : 1 ≤ ‖selectedValues v T i‖ := (norm_root_gt_one (hr _)).le
  exact (pow_le_pow_right₀ hx (show j.val ≤ m by omega)).trans
    (root_pow_norm_lt_four hm hev (hr _)).le

theorem schur_entry (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v)
    (T U : powersetCard (Fin m) k) :
    localDet v T * ‖schurMatrix h v T U‖ ≤ schurC k := by
  let W := (vandermonde v).submatrix (powersetCard.ofFinEmbEquiv.symm T)
    (powersetCard.ofFinEmbEquiv.symm U)
  have he : (vandermonde (selectedValues v T)).det * schurMatrix h v T U = W.det := by
    have ha := congrArg (fun A => A T U) (rowFactors_mul_schur h 1 hv)
    simpa only [rowFactors, diagonal_mul, one_pow, one_mul, one_smul, compound_entry] using ha
  have hb (i j) : ‖W i j‖ ≤ (4:ℝ) * (1*1) := by
    simp only [W, submatrix_apply, vandermonde_apply, norm_pow, mul_one]
    exact (pow_le_pow_right₀ (norm_root_gt_one (hr _)).le (Fin.isLt _).le).trans
      (root_pow_norm_lt_four hm hev (hr _)).le
  rw [localDet, ← norm_mul, he]
  by_cases hk : k = 0
  · subst k; simp [schurC]
  have _ : Nonempty (Fin k) := ⟨⟨0,Nat.pos_of_ne_zero hk⟩⟩
  have hh := norm_det_le_of_weighted_entries (w := fun _ => 1)
    (by norm_num : (0:ℝ) ≤ 4) (fun _ => zero_le_one) hb
  simpa [schurC, mul_comm] using hh

def monoMin (k : ℕ) := monoL k ^ 2 / (4 * monoC k)
def schurMin (k : ℕ) := schurL k ^ 2 / (4 * schurC k)

theorem monoMin_pos (k : ℕ) : 0 < monoMin k :=
  div_pos (pow_pos (monoL_pos _) _) (mul_pos (by norm_num) (monoC_pos _))
theorem schurMin_pos (k : ℕ) : 0 < schurMin k :=
  div_pos (pow_pos (schurL_pos _) _) (mul_pos (by norm_num) (schurC_pos _))

theorem rounding_rows (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    let N := (m.choose k:ℝ)
    let M := peak (monomialMatrix h v T)
    let S := peak (schurMatrix h v T)
    (monoMin k * N ≤ M ∧ M ≤ monoC k / 2 * N) ∧
      (schurMin k * N ≤ localDet v T * S ∧ localDet v T * S ≤ schurC k / 2 * N) := by
  have hc : Fintype.card (powersetCard (Fin m) k) = m.choose k := by
    rw [← Nat.card_eq_fintype_card, powersetCard.card, Nat.card_fin]
  have hM := (monomialMatrix_row_bounds hm hev h hr T).1
  have hS := (schurMatrix_row_bounds hm hev h hr hv T).1
  rw [← hc] at hM hS
  have he := scaled_peak (p := 1) zero_le_one (monoL_pos k).le (monoC_pos k)
    (monomialMatrix h v T) (by rw [one_mul]; exact hM)
    (fun i => by rw [one_mul]; exact mono_entry hm hev h hr T i)
  have hf := scaled_peak (localDet_pos hv T).le (schurL_pos k).le (schurC_pos k)
    (schurMatrix h v T) hS (schur_entry hm hev h hr hv T)
  rw [one_mul, hc] at he
  rw [hc] at hf
  exact ⟨he,hf⟩

def error {I : Type*} [Fintype I] (a : I → ℂ) (Δ : ℝ) := peak a / Δ

theorem rounding_order (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) {Δ : ℝ} (hΔ : 0 < Δ) :
    let M := error (monomialMatrix h v T) Δ
    let S := error (schurMatrix h v T) Δ
    (monoMin k * ((m.choose k:ℝ)/Δ) ≤ M ∧ M ≤ monoC k / 2 * ((m.choose k:ℝ)/Δ)) ∧
      (schurMin k / (monoC k / 2) ≤ localDet v T * (S/M) ∧
       localDet v T * (S/M) ≤ schurC k / 2 / monoMin k) := by
  obtain ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩ := rounding_rows hm hev h hr hv T
  have hn : 0 < (m.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have hp := lt_of_lt_of_le (mul_pos (monoMin_pos _) hn) hl
  dsimp only [error]
  simp only [← mul_div_assoc, div_le_div_iff_of_pos_right hΔ, div_div_div_cancel_right₀ hΔ.ne']
  refine ⟨⟨hl,hu⟩,?_⟩
  have hc := monoC_pos k
  have hs := schurMin_pos k
  have hm' := monoMin_pos k
  have hc' := schurC_pos k
  constructor
  · rw [le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hu hs.le).trans (by
      have := mul_le_mul_of_nonneg_right hl' (show 0 ≤ monoC k/2 by positivity)
      linarith)
  · rw [div_le_div_iff₀ hp hm']
    have := mul_le_mul_of_nonneg_right hu' hm'.le
    have := mul_le_mul_of_nonneg_left hl (show 0 ≤ schurC k/2 by positivity)
    linarith

end RSF.Sensitivity

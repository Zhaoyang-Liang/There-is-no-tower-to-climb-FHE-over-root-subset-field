import Artifact.Article.Bases.MonomialRowNorms
import Artifact.Article.Bases.SchurRowNorms
import Artifact.Support.LinearAlgebra.VandermondeBounds

/-! # Comparing the Schur and monomial symmetric evaluation rows -/

noncomputable section
namespace RSF

open RSFBase Set Matrix

variable {k m : ℕ}

/-- Ratio of the Euclidean row norms, using the same root subset in both bases. -/
def rowRatio (h : k ≤ m) (v : Fin m → ℂ) (T : powersetCard (Fin m) k) : ℝ :=
  Real.sqrt (∑ U, ‖schurMatrix h v T U‖ ^ 2) /
    Real.sqrt (∑ U, ‖monomialMatrix h v T U‖ ^ 2)

theorem rowRatio_nonneg (h : k ≤ m) (v : Fin m → ℂ) (T : powersetCard (Fin m) k) :
    0 ≤ rowRatio h v T := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

variable (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v)
include hm hev hr hv

/-- Multiplying the ratio by the local Vandermonde determinant removes
all dependence on the degree from the comparison constants. -/
theorem scaled_rowRatio_bounds (T : powersetCard (Fin m) k) :
    ((10 : ℝ) ^ k)⁻¹ / (k.factorial * (4 : ℝ) ^ k) ≤
        ‖(vandermonde (selectedValues v T)).det‖ * rowRatio h v T ∧
      ‖(vandermonde (selectedValues v T)).det‖ * rowRatio h v T ≤
        (4 ^ k * Real.sqrt ((k : ℝ) ^ k)) * Real.sqrt k.factorial := by
  obtain ⟨hM, hM'⟩ := monomialMatrix_row_bounds hm hev h hr T
  obtain ⟨hS, hS'⟩ := schurMatrix_row_bounds hm hev h hr hv T
  have hN : (0 : ℝ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos h)
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos := lt_of_lt_of_le
    (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hf)) (Real.sqrt_pos.mpr hN)) hM
  rw [rowRatio, ← mul_div_assoc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · refine le_trans ?_ hS
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hM' (by positivity)).trans ?_
    exact le_of_eq (by ring)
  · refine hS'.trans ?_
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hf)] at hM
    rw [mul_assoc (4 ^ k * _)]
    exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- Uniform root spacing a/m bounds the ratio on every row. -/
theorem rowRatio_le_of_spacing {a : ℝ} (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → a / (m : ℝ) ≤ ‖v i - v j‖)
    (T : powersetCard (Fin m) k) :
    rowRatio h v T ≤
      ((4 ^ k * Real.sqrt ((k : ℝ) ^ k)) * Real.sqrt k.factorial / a ^ k.choose 2) *
        (m : ℝ) ^ k.choose 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd : (a / (m : ℝ)) ^ k.choose 2 ≤ ‖(vandermonde (selectedValues v T)).det‖ :=
    le_norm_det_vandermonde (by positivity) fun i j hij =>
      hsep _ _ ((powersetCard.ofFinEmbEquiv.symm T).injective.ne hij.symm)
  have hu := (mul_le_mul_of_nonneg_right hd (rowRatio_nonneg h v T)).trans
    (scaled_rowRatio_bounds hm hev h hr hv T).2
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (rowRatio _ _ _)]
  exact hu

/-- A row of diameter at most D/m attains the matching lower bound. -/
theorem le_rowRatio_of_diameter (T : powersetCard (Fin m) k) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ i j, i ≠ j → ‖selectedValues v T i - selectedValues v T j‖ ≤ D / m) :
    (((10 : ℝ) ^ k)⁻¹ / (k.factorial * (4 : ℝ) ^ k) / D ^ k.choose 2) *
        (m : ℝ) ^ k.choose 2 ≤ rowRatio h v T := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd : ‖(vandermonde (selectedValues v T)).det‖ ≤ (D / (m : ℝ)) ^ k.choose 2 :=
    norm_det_vandermonde_le fun i j hij => hdiam j i hij.symm
  have hl := (scaled_rowRatio_bounds hm hev h hr hv T).1.trans
    (mul_le_mul_of_nonneg_right hd (rowRatio_nonneg h v T))
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hl
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (rowRatio _ _ _)]
  exact hl


/-- Combined comparison including the maximum over all rows. The localized
hypothesis is needed only for the selected row on the left. -/
theorem rowRatio_max_bounds_of_spacing_diameter {a : ℝ} (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → a / (m : ℝ) ≤ ‖v i - v j‖)
    (T : powersetCard (Fin m) k) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ i j, i ≠ j → ‖selectedValues v T i - selectedValues v T j‖ ≤ D / m) :
    let R := Finset.univ.sup' ⟨T, Finset.mem_univ _⟩ (rowRatio h v)
    (((10 : ℝ) ^ k)⁻¹ / (k.factorial * (4 : ℝ) ^ k) / D ^ k.choose 2) *
        (m : ℝ) ^ k.choose 2 ≤ rowRatio h v T ∧
      rowRatio h v T ≤ R ∧
      R ≤ ((4 ^ k * Real.sqrt ((k : ℝ) ^ k)) * Real.sqrt k.factorial / a ^ k.choose 2) *
        (m : ℝ) ^ k.choose 2 := by
  exact ⟨le_rowRatio_of_diameter hm hev h hr hv T hD hdiam,
    Finset.le_sup' _ (Finset.mem_univ _),
    Finset.sup'_le _ _ (fun U _ => rowRatio_le_of_spacing hm hev h hr hv ha hsep U)⟩

end RSF

import Artifact.Article.Bases.SchurMatrix
import Artifact.Support.LinearAlgebra.RealRowOperator
import Artifact.Support.LinearAlgebra.SelectedGram

/-! # Real-input Schur row factors from two determinants -/

namespace RSF
open RSFBase Matrix Set

variable {k m : ℕ} {v : Fin m → ℂ}

/-- The column of the empty partition is identically one, so no row vanishes. -/
theorem schurMatrix_constant_column {F : Type*} [Field F] (h : k ≤ m)
    {x : Fin m → F} (hx : Function.Injective x) (T : powersetCard (Fin m) k) :
    schurMatrix h x T (tupleSubsetEquiv h ⟨fun _ => 0, monotone_const⟩) = 1 := by
  rw [schurMatrix, of_apply, Equiv.symm_apply_apply, schurValue]
  change (Matrix.of fun i j : Fin k => selectedValues x T i ^ (0 + j.val)).det /
      (vandermonde (selectedValues x T)).det = 1
  simp only [Nat.zero_add]
  exact div_self (selected_vandermonde_ne_zero hx T)

theorem schurMatrix_row_sq_pos (h : k ≤ m) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    0 < ∑ U, ‖schurMatrix h v T U‖ ^ 2 := by
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨tupleSubsetEquiv h ⟨fun _ => 0, monotone_const⟩, Finset.mem_univ _, ?_⟩
  rw [schurMatrix_constant_column h hv, norm_one, one_pow]
  exact zero_lt_one

/-- The unnormalized Vandermonde row minors have a common Vandermonde factor.
Its square appears in the bilinear determinant and its squared norm in the
Hermitian determinant. In particular the latter is real. -/
theorem schur_row_determinants (h : k ≤ m) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    let W := (vandermonde v).submatrix (powersetCard.ofFinEmbEquiv.symm T) id
    let Δ := (vandermonde (selectedValues v T)).det
    (W * Wᵀ).det = Δ ^ 2 * ∑ U, schurMatrix h v T U ^ 2 ∧
    (W * Wᴴ).det = ((‖Δ‖ ^ 2 * ∑ U, ‖schurMatrix h v T U‖ ^ 2 : ℝ) : ℂ) := by
  intro W Δ
  have he (U : powersetCard (Fin m) k) :
      compound k (vandermonde v) T U = Δ * schurMatrix h v T U := by
    obtain ⟨a, rfl⟩ := (tupleSubsetEquiv h).surjective U
    rw [schurMatrix, of_apply, Equiv.symm_apply_apply, vandermonde_compound_schur h hv]
  constructor
  · refine (det_selected_mul_transpose (vandermonde v) T).trans ?_
    simp only [he, mul_pow, Finset.mul_sum]
  · refine (det_selected_mul_conjTranspose (vandermonde v) T).trans ?_
    simp only [he, norm_mul, mul_pow, Finset.mul_sum]

/-- The denominator is a strictly positive real number for distinct nodes. -/
theorem schur_row_gram_pos (h : k ≤ m) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    let W := (vandermonde v).submatrix (powersetCard.ofFinEmbEquiv.symm T) id
    0 < (W * Wᴴ).det.re := by
  intro W
  rw [(schur_row_determinants h hv T).2, Complex.ofReal_re]
  exact mul_pos (pow_pos (norm_pos_iff.mpr (selected_vandermonde_ne_zero hv T)) _)
    (schurMatrix_row_sq_pos h hv T)

/-- U33. The ratio of squared operator norms on real and complex inputs is
computed by the two k-by-k determinants. The second is positive real. -/
theorem schur_row_factor_ratio (h : k ≤ m) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    let W := (vandermonde v).submatrix (powersetCard.ofFinEmbEquiv.symm T) id
    let s := schurMatrix h v T
    ‖realRowOperator s‖ ^ 2 / (Real.sqrt (∑ U, ‖s U‖ ^ 2)) ^ 2 =
      (1 / 2 : ℝ) * (1 + ‖(W * Wᵀ).det‖ / (W * Wᴴ).det.re) := by
  intro W s
  have hs := schurMatrix_row_sq_pos h hv T
  have hd : ‖(vandermonde (selectedValues v T)).det‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (selected_vandermonde_ne_zero hv T))
  obtain ⟨ht, hh⟩ := schur_row_determinants h hv T
  rw [norm_realRowOperator_sq, Real.sq_sqrt hs.le, ht, hh, Complex.ofReal_re, norm_mul,
    norm_pow, mul_div_mul_left _ _ hd]
  unfold s
  field_simp

end RSF

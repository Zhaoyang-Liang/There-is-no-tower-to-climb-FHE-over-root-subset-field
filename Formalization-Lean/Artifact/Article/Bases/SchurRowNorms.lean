import Artifact.Support.Combinatorics.ChooseBounds
import Artifact.Support.LinearAlgebra.CompoundNorms
import Artifact.Article.Bases.SchurMatrix
import Artifact.Article.Bases.VandermondeNorms

/-! # Schur evaluation row norms -/

noncomputable section
namespace RSF
open RSFBase Matrix Set

variable {k m : ℕ} {v : Fin m → ℂ}

/-- Convert the norm of a compound row to a Schur row norm.
The factor is the scaled Vandermonde determinant on the selected roots. -/
theorem compound_row_norm_eq_schur (h : k ≤ m) (c : ℂ)
    (hv : Function.Injective v) (T : powersetCard (Fin m) k) :
    Real.sqrt (∑ U, ‖compound k (c • vandermonde v) T U‖ ^ 2) =
      ‖c‖ ^ k * (‖(vandermonde (selectedValues v T)).det‖ *
        Real.sqrt (∑ U, ‖schurMatrix h v T U‖ ^ 2)) := by
  have he (U : powersetCard (Fin m) k) :
      compound k (c • vandermonde v) T U =
      (c ^ k * (vandermonde (selectedValues v T)).det) * schurMatrix h v T U := by
    rw [← rowFactors_mul_schur h c hv, rowFactors, diagonal_mul]
  simp_rw [he, norm_mul, norm_pow, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (norm_nonneg _) _),
    Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- With the normalized Vandermonde matrix, the compound row norm lies
between the reciprocal kth power of 10 and the kth power of 4. -/
theorem normalizedV_compound_row_bounds (hm : 2 ≤ m) (hev : Even m)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    let V := (Real.sqrt m : ℂ)⁻¹ • vandermonde v
    ((10 : ℝ) ^ k)⁻¹ ≤ Real.sqrt (∑ U, ‖compound k V T U‖ ^ 2) ∧
    Real.sqrt (∑ U, ‖compound k V T U‖ ^ 2) ≤ 4 ^ k := by
  exact ⟨le_sqrt_sum_sq_compound_row_of_rightInverse (normalizedV_mul_inv hm hv)
    (by norm_num) (normalizedV_inv_col hm hev hr hv) T,
    sqrt_sum_sq_compound_row_le (by norm_num) (normalizedV_row hm hev hr) T⟩

/-- The two bounds on the Schur row in terms of the number of subsets. -/
theorem schurMatrix_row_bounds (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    ((10 : ℝ) ^ k)⁻¹ * Real.sqrt (m.choose k) ≤
      ‖(vandermonde (selectedValues v T)).det‖ *
        Real.sqrt (∑ U, ‖schurMatrix h v T U‖ ^ 2) ∧
    ‖(vandermonde (selectedValues v T)).det‖ *
        Real.sqrt (∑ U, ‖schurMatrix h v T U‖ ^ 2) ≤
      (4 ^ k * Real.sqrt ((k : ℝ) ^ k)) * Real.sqrt (m.choose k) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Real.sqrt m) ^ k := pow_pos (Real.sqrt_pos.mpr hm') _
  have he : (Real.sqrt m) ^ k = Real.sqrt ((m : ℝ) ^ k) := by
    conv_lhs => rw [← Real.sqrt_sq hp.le, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hm'.le]
  have hlo : Real.sqrt (m.choose k) ≤ (Real.sqrt m) ^ k := by
    rw [he]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.choose_le_pow m k)
  have hhi : (Real.sqrt m) ^ k ≤ Real.sqrt ((k : ℝ) ^ k) * Real.sqrt (m.choose k) := by
    rw [he, ← Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg k) _)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast pow_le_pow_mul_choose h)
  obtain ⟨hl, hu⟩ := normalizedV_compound_row_bounds hm hev hr hv T
  rw [compound_row_norm_eq_schur h _ hv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, ← div_eq_inv_mul, le_div_iff₀ hp] at hl
  rw [compound_row_norm_eq_schur h _ hv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, ← div_eq_inv_mul, div_le_iff₀ hp] at hu
  refine ⟨(mul_le_mul_of_nonneg_left hlo (by positivity)).trans hl, hu.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hhi (by positivity)

end RSF

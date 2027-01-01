import Artifact.Support.LinearAlgebra.CompoundNorms

/-! # Hadamard's bound for a weighted entrywise majorant -/

namespace RSFBase
open Matrix
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- With entries bounded by one, the diagonal of the row Gram matrix is at
most the dimension. Its determinant is the square of the determinant norm. -/
theorem norm_det_le_of_entries_le_one {A : Matrix I I ℂ} (h : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ Real.sqrt ((Fintype.card I : ℝ) ^ Fintype.card I) := by
  have ht : (A * Aᴴ).det.re = ‖A.det‖ ^ 2 := by
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.sq_norm]
  apply Real.le_sqrt_of_sq_le
  rw [← ht]
  refine re_det_le_pow_of_diag_le (posSemidef_self_mul_conjTranspose A)
    (Nat.cast_pos.mpr Fintype.card_pos) fun i => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, ← Complex.sq_norm]
  calc
    _ ≤ ∑ _ : I, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => pow_le_one₀ (norm_nonneg _) (h i j)
    _ = _ := by simp

/-- Extract common row and column weights before applying Hadamard's bound.
A vanishing weight forces the corresponding entries to vanish, so no
strict positivity or nonsingularity is required. -/
theorem norm_det_le_of_weighted_entries {A : Matrix I I ℂ} {w : I → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i j, ‖A i j‖ ≤ c * (w i * w j)) :
    ‖A.det‖ ≤ Real.sqrt ((Fintype.card I : ℝ) ^ Fintype.card I) *
      c ^ Fintype.card I * ∏ i, w i ^ 2 := by
  let D := diagonal fun i => (w i : ℂ)
  let d (i j : I) : ℝ := c * (w i * w j)
  let E : Matrix I I ℂ := Matrix.of fun i j => A i j / (d i j : ℂ)
  have hd (i j) : 0 ≤ d i j := mul_nonneg hc (mul_nonneg (hw i) (hw j))
  have he (i j) : ‖E i j‖ ≤ 1 := by
    rw [show E i j = _ from Matrix.of_apply _ i j, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hd i j)]
    rcases (hd i j).eq_or_lt with hz | hp
    · rw [← hz, div_zero]
      exact zero_le_one
    · exact (div_le_one hp).mpr (h i j)
  have ha : A = (c : ℂ) • (D * E * D) := by
    ext i j
    simp only [D, E, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.of_apply]
    have ht : (d i j : ℂ) * (A i j / (d i j : ℂ)) = A i j := by
      by_cases hz : d i j = 0
      · have h0 : A i j = 0 := norm_le_zero_iff.mp ((h i j).trans_eq hz)
        rw [h0, zero_div, mul_zero]
      · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)
    calc
      A i j = _ := ht.symm
      _ = _ := by simp only [d, Complex.ofReal_mul]; ring
  have hD : ‖D.det‖ = ∏ i, w i := by
    simp only [D, det_diagonal, norm_prod, Complex.norm_real, Real.norm_of_nonneg (hw _)]
  rw [ha, det_smul, det_mul, det_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hc, norm_mul, norm_mul, hD, Finset.prod_pow]
  calc
    _ = ‖E.det‖ * c ^ Fintype.card I * (∏ i, w i) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_det_le_of_entries_le_one he) (pow_nonneg hc _))
      (sq_nonneg _)

theorem hadamard_three {A : Matrix (Fin 3) (Fin 3) ℂ} {w : Fin 3 → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i) (h : ∀ i j, ‖A i j‖ ≤ c * (w i * w j)) :
    ‖A.det‖ ≤ (26 / 5 : ℝ) * c ^ 3 * ((w 0)^2 * (w 1)^2 * (w 2)^2) := by
  refine (norm_det_le_of_weighted_entries hc hw h).trans ?_
  rw [Fintype.card_fin, Fin.prod_univ_three]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hc _))
    (by positivity)
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

end RSFBase

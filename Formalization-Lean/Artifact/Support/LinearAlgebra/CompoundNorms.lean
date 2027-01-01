import Artifact.Support.LinearAlgebra.Compound
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Row bounds for the compound of a complex matrix -/

noncomputable section
namespace RSFBase
open Matrix Set
open scoped ComplexOrder

variable {k : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- Arithmetic-geometric mean in the form needed for eigenvalues,
including the case of an empty family. -/
private theorem prod_le_pow_of_sum_le (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    {C : ℝ} (hC : 0 < C) (hs : ∑ i, x i ≤ Fintype.card I * C) :
    ∏ i, x i ≤ C ^ Fintype.card I := by
  rw [← div_le_one (pow_pos hC _)]
  calc
    _ = ∏ i, x i / C := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ i, Real.exp (x i / C - 1) :=
      Finset.prod_le_prod (fun i _ => div_nonneg (hx i) hC.le)
        (fun i _ => by simpa using Real.add_one_le_exp (x i / C - 1))
    _ ≤ 1 := by
      rw [← Real.exp_sum, Real.exp_le_one_iff, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_nonpos, div_le_iff₀ hC]
      exact hs

/-- A common upper bound on the diagonal of a positive semidefinite matrix
bounds its determinant. Apply arithmetic-geometric mean to the eigenvalues. -/
theorem re_det_le_pow_of_diag_le [DecidableEq I] {A : Matrix I I ℂ} (hA : A.PosSemidef)
    {C : ℝ} (hC : 0 < C) (hdiag : ∀ i, (A i i).re ≤ C) :
    A.det.re ≤ C ^ Fintype.card I := by
  have ht : ∑ i, hA.isHermitian.eigenvalues i = ∑ i, (A i i).re := by
    have h := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues.symm
    simpa [Matrix.trace, Complex.re_sum] using h
  rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
  change (((∏ i, hA.isHermitian.eigenvalues i : ℝ) : ℂ)).re ≤ _
  rw [Complex.ofReal_re]
  apply prod_le_pow_of_sum_le _ hA.eigenvalues_nonneg hC
  rw [ht]
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (A i i).re) C (fun i _ => hdiag i)

variable [LinearOrder I] [LinearOrder J]

/-- Cauchy-Binet for the Gram matrix of the selected rows. -/
theorem sum_sq_compound_row_eq_det (A : Matrix I J ℂ) (s : powersetCard I k) :
    ((∑ t, ‖compound k A s t‖ ^ 2 : ℝ) : ℂ) =
      ((A * Aᴴ).submatrix (powersetCard.ofFinEmbEquiv.symm s)
        (powersetCard.ofFinEmbEquiv.symm s)).det := by
  rw [← compound_entry, compound_mul, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [compound_entry, compound_entry, ← conjTranspose_submatrix, det_conjTranspose,
    Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- A uniform bound on the Euclidean norms of the original rows
gives its kth power as a bound on the compound rows. -/
theorem sqrt_sum_sq_compound_row_le {A : Matrix I J ℂ} {C : ℝ} (hC : 0 < C)
    (ha : ∀ i, (∑ j, ‖A i j‖ ^ 2) ≤ C ^ 2) (s : powersetCard I k) :
    Real.sqrt (∑ t, ‖compound k A s t‖ ^ 2) ≤ C ^ k := by
  refine Real.sqrt_le_iff.mpr ⟨(pow_pos hC _).le, ?_⟩
  rw [← Complex.ofReal_re (∑ t, ‖compound k A s t‖ ^ 2), sum_sq_compound_row_eq_det,
    ← pow_mul, Nat.mul_comm, pow_mul]
  conv_rhs => rw [← Fintype.card_fin k]
  refine re_det_le_pow_of_diag_le
    ((posSemidef_self_mul_conjTranspose A).submatrix _) (pow_pos hC _) fun i => ?_
  simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, ← Complex.sq_norm]
  exact ha _

/-- A bounded right inverse prevents any row of the compound from being small. -/
theorem le_sqrt_sum_sq_compound_row_of_rightInverse {A : Matrix I J ℂ} {B : Matrix J I ℂ}
    (hAB : A * B = 1) {D : ℝ} (hD : 0 < D)
    (hb : ∀ i, (∑ j, ‖B j i‖ ^ 2) ≤ D ^ 2) (s : powersetCard I k) :
    (D ^ k)⁻¹ ≤ Real.sqrt (∑ t, ‖compound k A s t‖ ^ 2) := by
  have hb' : Real.sqrt (∑ t, ‖compound k B t s‖ ^ 2) ≤ D ^ k := by
    have h := sqrt_sum_sq_compound_row_le (A := Bᵀ) hD hb s
    simpa only [compound_entry, ← transpose_submatrix, det_transpose] using h
  have hid : (compound k A * compound k B) s s = 1 := by
    rw [← compound_mul, hAB, compound, Matrix.toLin_one, exteriorPower.map_id,
      LinearMap.toMatrix_id, Matrix.one_apply_eq]
  rw [← one_div, div_le_iff₀ (pow_pos hD _)]
  calc
    (1 : ℝ) = ‖(compound k A * compound k B) s s‖ := by rw [hid, norm_one]
    _ ≤ ∑ t, ‖compound k A s t * compound k B t s‖ := by
      rw [Matrix.mul_apply]
      exact norm_sum_le _ _
    _ = ∑ t, ‖compound k A s t‖ * ‖compound k B t s‖ := by simp only [norm_mul]
    _ ≤ Real.sqrt (∑ t, ‖compound k A s t‖ ^ 2) *
        Real.sqrt (∑ t, ‖compound k B t s‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)

end RSFBase

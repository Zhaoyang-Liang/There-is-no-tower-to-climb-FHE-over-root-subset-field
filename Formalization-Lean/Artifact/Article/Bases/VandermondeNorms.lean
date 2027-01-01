import Artifact.Article.Fields.RootBounds
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Ring.GeomSum

/-! # Normalized Vandermonde matrices for roots of the trinomial

A geometric sum verifies the interpolation formula entry by entry. Bounds for
the squared Euclidean row and column norms follow from the radii of the roots.
-/

noncomputable section
namespace RSF

open Matrix

variable {m : ℕ}

private theorem sqrt_degree_ne_zero (hm : 2 ≤ m) : (Real.sqrt m : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'

theorem normalizedV_mul_inv (hm : 2 ≤ m) {v : Fin m → ℂ} (hv : Function.Injective v) :
    ((Real.sqrt m : ℂ)⁻¹ • vandermonde v) * ((Real.sqrt m : ℂ)⁻¹ • vandermonde v)⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  rw [det_smul]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (sqrt_degree_ne_zero hm)))
    (det_vandermonde_ne_zero_iff.mpr hv))

/-- The derivative denominator in the interpolation formula is bounded away from zero. -/
theorem root_derivative_lower {z : ℂ} (hz : z ^ m - z + 2 = 0) :
    (m : ℝ) - 1 ≤ ‖(m : ℂ) * z ^ (m - 1) - 1‖ := by
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_mul, norm_natCast, norm_pow, norm_one]
  exact sub_le_sub_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_pow₀ (norm_root_gt_one hz).le)) _

private theorem eval_geom_coeff (hm : 2 ≤ m) {z w : ℂ}
    (hz : z ^ m - z + 2 = 0) (hw : w ^ m - w + 2 = 0) :
    (∑ j : Fin m, z ^ j.val *
      (w ^ (m - 1 - j.val) - if j.val = 0 then 1 else 0)) =
      if z = w then (m : ℂ) * w ^ (m - 1) - 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => z ^ j * (w ^ (m - 1 - j) - if j = 0 then 1 else 0))]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, show 0 < m by omega, ite_true, pow_zero]
  split_ifs with he
  · rw [he, geom_sum₂_self]
  · apply sub_eq_zero.mpr
    apply mul_right_cancel₀ (sub_ne_zero.mpr he)
    rw [geom_sum₂_mul, one_mul]
    linear_combination hz - hw

/-- The coefficients of the scaled Lagrange interpolation polynomial at root `v i`. -/
theorem normalizedV_inv_entry (hm : 2 ≤ m) {v : Fin m → ℂ} (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : Function.Injective v) (j i : Fin m) :
    ((Real.sqrt m : ℂ)⁻¹ • vandermonde v)⁻¹ j i =
    (Real.sqrt m : ℂ) / ((m : ℂ) * v i ^ (m - 1) - 1) *
      (v i ^ (m - 1 - j.val) - if j.val = 0 then 1 else 0) := by
  let A := (Real.sqrt m : ℂ)⁻¹ • vandermonde v
  let B : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun b a =>
    (Real.sqrt m : ℂ) / ((m : ℂ) * v a ^ (m - 1) - 1) *
      (v a ^ (m - 1 - b.val) - if b.val = 0 then 1 else 0)
  suffices A * B = 1 from congrArg (fun M => M j i) (Matrix.inv_eq_right_inv this)
  ext a b
  have hd : (m : ℂ) * v b ^ (m - 1) - 1 ≠ 0 := by
    apply norm_pos_iff.mp
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact lt_of_lt_of_le (by linarith) (root_derivative_lower (hr b))
  let d := (m : ℂ) * v b ^ (m - 1) - 1
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = d⁻¹ * ∑ t : Fin m, v a ^ t.val *
        (v b ^ (m - 1 - t.val) - if t.val = 0 then 1 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [A, B, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, vandermonde_apply, d]
      have hs := sqrt_degree_ne_zero hm
      field_simp
    _ = _ := by
      simp only [eval_geom_coeff hm (hr a) (hr b), hv.eq_iff]
      split_ifs
      · exact inv_mul_cancel₀ hd
      · exact mul_zero _

private theorem sum_sq_of_uniform_bound {w : Fin m → ℂ} {b : ℝ}
    (h : ∀ i, ‖w i‖ ≤ b) : (∑ i, ‖w i‖ ^ 2) ≤ (m : ℝ) * b ^ 2 := by
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => ‖w i‖ ^ 2) (b ^ 2)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

theorem normalizedV_row (hm : 2 ≤ m) (hev : Even m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (i : Fin m) :
    (∑ j, ‖((Real.sqrt m : ℂ)⁻¹ • vandermonde v) i j‖ ^ 2) ≤ 4 ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine (sum_sq_of_uniform_bound (w := fun j => ((Real.sqrt m : ℂ)⁻¹ • vandermonde v) i j)
    (b := (Real.sqrt m)⁻¹ * 4) ?_).trans ?_
  · intro j
    rw [Matrix.smul_apply, smul_eq_mul, vandermonde_apply, norm_mul, norm_inv,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (norm_root_gt_one (hr i)).le j.isLt.le).trans
        (root_pow_norm_lt_four hm hev (hr i)).le) (by positivity)
  · rw [mul_pow, inv_pow, Real.sq_sqrt hm'.le, ← mul_assoc, mul_inv_cancel₀ hm'.ne', one_mul]

theorem normalizedV_inv_col_sharp (hm : 2 ≤ m) (hev : Even m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) (i : Fin m) :
    (∑ j, ‖((Real.sqrt m : ℂ)⁻¹ • vandermonde v)⁻¹ j i‖ ^ 2) ≤
      (5 * (m : ℝ) / (m - 1)) ^ 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℝ) < m - 1 := by linarith
  refine (sum_sq_of_uniform_bound (w := fun j => ((Real.sqrt m : ℂ)⁻¹ • vandermonde v)⁻¹ j i)
    (b := Real.sqrt m / (m - 1) * 5) ?_).trans ?_
  · intro j
    rw [normalizedV_inv_entry hm hr hv, norm_mul, norm_div,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hd
      (root_derivative_lower (hr i))) ?_ (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    have he : ‖v i‖ ^ (m - 1 - j.val) < 4 :=
      (pow_le_pow_right₀ (norm_root_gt_one (hr i)).le
        (show m - 1 - j.val ≤ m by omega)).trans_lt (root_pow_norm_lt_four hm hev (hr i))
    split_ifs <;> simp only [norm_one, norm_zero] <;> linarith
  · rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [div_pow]
    exact le_of_eq (by ring)

theorem normalizedV_inv_col (hm : 2 ≤ m) (hev : Even m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) (i : Fin m) :
    (∑ j, ‖((Real.sqrt m : ℂ)⁻¹ • vandermonde v)⁻¹ j i‖ ^ 2) ≤ 10 ^ 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℝ) < m - 1 := by linarith
  refine (normalizedV_inv_col_sharp hm hev hr hv i).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [div_le_iff₀ hd]
  linarith

end RSF

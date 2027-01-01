import Artifact.Support.LinearAlgebra.PerturbedFourier
import Artifact.Support.LinearAlgebra.OperatorReindex
import Artifact.Article.Fields.RootLocations
import Artifact.Article.Bases.VandermondeNorms

/-!
# Uniform bounds for the univariate transform

The roots are exponential perturbations of the m-th roots of −1.
Interpolation expresses the inverse as a reversed transpose with a
rank-one correction and a diagonal factor controlled by the derivative.
-/

namespace RSF
open Matrix RSFBase
open scoped Matrix.Norms.L2Operator Real ComplexConjugate
variable {m : ℕ}


/-- The normalized transform on distinct nodes is nonsingular. -/
theorem normalizedV_isUnit_det (hm : 2 ≤ m) {v : Fin m → ℂ} (hv : Function.Injective v) :
    IsUnit ((Real.sqrt m : ℂ)⁻¹ • vandermonde v).det := by
  have he := congrArg Matrix.det (normalizedV_mul_inv hm hv)
  rw [det_mul, det_one] at he
  exact isUnit_iff_ne_zero.mpr fun h => by simp [h] at he

/-- The principal logarithm controls both the radial and angular displacements. -/
theorem root_log_norm_le (hm : 2 ≤ m) (hev : Even m) {z : ℂ} (hz : z ^ m - z + 2 = 0) :
    ‖Complex.log (2 - z)‖ ≤ Real.log 4 + π / 2 := by
  have he : ‖2 - z‖ = ‖z‖ ^ m := by
    rw [← norm_pow, show z ^ m = z - 2 by linear_combination hz, norm_sub_rev]
  have lower : 1 ≤ ‖2 - z‖ := he.symm ▸ one_le_pow₀ (norm_root_gt_one hz).le
  have upper : ‖2 - z‖ ≤ 4 := he.trans_le (root_pow_norm_lt_four hm hev hz).le
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg lower)]
  exact add_le_add (Real.log_le_log (by linarith) upper)
    (Complex.abs_arg_le_pi_div_two_iff.mpr (root_shift_re_pos hm hev hz).le)

/-- A dimension-free Euclidean operator bound for the univariate transform. -/
theorem normalizedV_l2_opNorm_le (hm : 2 ≤ m) (hev : Even m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    ‖(Real.sqrt m : ℂ)⁻¹ • vandermonde v‖ ≤ Real.exp (Real.log 4 + π / 2) := by
  let ω i := sectorCenter m (v i)
  have hω (i) : ω i ^ m = -1 := sectorCenter_pow hm hev (hr i)
  have hinj : Function.Injective ω := fun i j h => hv (sector_unique hm hev (hr i) (hr j) h)
  exact normalized_vandermonde_l2_opNorm_le_of_exp (by omega) (by simp : ‖(-1 : ℂ)‖ = 1)
    hω hinj v (fun i => Complex.log (2 - v i)) (fun i => root_exp_sector m _)
    (add_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
    (fun i => root_log_norm_le hm hev (hr i))

private theorem normalizedV_correction_le (hm : 2 ≤ m) :
    ‖(Matrix.of fun j (_ : Fin m) => if (j : Fin m).val = 0 then (Real.sqrt m : ℂ)⁻¹
      else 0)‖ ≤ 1 := by
  let E : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j _ =>
    if j.val = 0 then (Real.sqrt m : ℂ)⁻¹ else 0
  let j₀ : Fin m := ⟨0, by omega⟩
  have hj (j : Fin m) : j.val = 0 ↔ j = j₀ := ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  change ‖E‖ ≤ 1
  rw [← l2_opNorm_transpose, l2_opNorm_le_iff_sum_sq _ zero_le_one]
  intro u
  have hmul (i) : (Eᵀ *ᵥ u) i = (Real.sqrt m : ℂ)⁻¹ * u j₀ := by
    simp [mulVec, dotProduct, E, hj, ite_mul]
  simp only [hmul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt hm'.le, ← mul_assoc, mul_inv_cancel₀ hm'.ne', one_mul, one_pow]
  exact Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j₀)

private theorem normalizedV_derivative_le (hm : 2 ≤ m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) :
    ‖diagonal (fun i => (m : ℂ) / ((m : ℂ) * v i ^ (m - 1) - 1))‖ ≤
      (m : ℝ) / (m - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) - 1 := by linarith
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [norm_div, norm_natCast]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos (root_derivative_lower (hr i))

/-- The derivative lower bound retains the exact factor m/(m−1). -/
theorem normalizedV_inv_l2_opNorm_le_sharp (hm : 2 ≤ m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    ‖((Real.sqrt m : ℂ)⁻¹ • vandermonde v)⁻¹‖ ≤
      (‖(Real.sqrt m : ℂ)⁻¹ • vandermonde v‖ + 1) * ((m : ℝ) / (m - 1)) := by
  let V := (Real.sqrt m : ℂ)⁻¹ • vandermonde v
  let B := Vᵀ.submatrix Fin.revPerm (Equiv.refl (Fin m))
  let E : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j _ =>
    if j.val = 0 then (Real.sqrt m : ℂ)⁻¹ else 0
  let d := fun i => (m : ℂ) / ((m : ℂ) * v i ^ (m - 1) - 1)
  have hs : (Real.sqrt m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hs2 : (Real.sqrt m : ℂ) ^ 2 = m := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have he : V⁻¹ = (B - E) * diagonal d := by
    ext j i
    change ((Real.sqrt m : ℂ)⁻¹ • vandermonde v)⁻¹ j i = _
    rw [normalizedV_inv_entry hm hr hv, mul_diagonal, Matrix.sub_apply]
    simp only [B, V, E, d, submatrix_apply, Equiv.refl_apply, Fin.revPerm_apply,
      transpose_apply, Matrix.smul_apply, smul_eq_mul, vandermonde_apply, Fin.val_rev,
      show m - (j.val + 1) = m - 1 - j.val by omega, Matrix.of_apply]
    generalize ((m : ℂ) * v i ^ (m - 1) - 1) = a
    rw [← hs2, div_eq_mul_inv, div_eq_mul_inv]
    split_ifs <;> field_simp
    ring
  have hB : ‖B‖ = ‖V‖ := by
    unfold B
    rw [l2_opNorm_submatrix_equiv, l2_opNorm_transpose]
  have hE : ‖E‖ ≤ 1 := normalizedV_correction_le hm
  have hBE : ‖B - E‖ ≤ ‖V‖ + 1 := (norm_sub_le B E).trans (add_le_add hB.le hE)
  change ‖V⁻¹‖ ≤ (‖V‖ + 1) * _
  rw [he]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul hBE (normalizedV_derivative_le hm hr) (norm_nonneg _) (by positivity))

/-- A dimension-free Euclidean operator bound for the inverse transform. -/
theorem normalizedV_inv_l2_opNorm_le (hm : 2 ≤ m) (hev : Even m) {v : Fin m → ℂ}
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    ‖((Real.sqrt m : ℂ)⁻¹ • vandermonde v)⁻¹‖ ≤ (Real.exp (Real.log 4 + π / 2) + 1) * 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) - 1 := by linarith
  apply (normalizedV_inv_l2_opNorm_le_sharp hm hr hv).trans
  exact mul_le_mul (add_le_add_left (normalizedV_l2_opNorm_le hm hev hr hv) _)
    ((div_le_iff₀ hpos).mpr (by linarith)) (by positivity) (by positivity)

end RSF

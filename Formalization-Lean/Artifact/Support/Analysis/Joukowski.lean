import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Lifting an ellipse to the Joukowski annulus -/

namespace RSFBase
open Complex

/-- The semiaxis inequality bounds the sum of distances to the two foci. -/
theorem ellipse_focus_sum_le {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (hab : a ^ 2 - b ^ 2 = 1) {t : ℂ}
    (hell : (t.re / a) ^ 2 + (t.im / b) ^ 2 ≤ 1) :
    ‖t + 1‖ + ‖t - 1‖ ≤ 2 * a := by
  let x := t.re / a
  let y := t.im / b
  change x ^ 2 + y ^ 2 ≤ 1 at hell
  have hx : t.re = a * x := (mul_div_cancel₀ _ (by linarith : a ≠ 0)).symm
  have hy : t.im = b * y := (mul_div_cancel₀ _ hb.ne').symm
  have hxx : -1 ≤ x ∧ x ≤ 1 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg y]) zero_le_one
  have hn := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hell)
  have hp : ‖t + 1‖ ≤ a + x := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
    rw [Complex.sq_norm, normSq_apply, add_re, add_im, one_re, one_im, hx, hy]
    linear_combination hn + (x ^ 2 - 1) * hab
  have hm : ‖t - 1‖ ≤ a - x := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
    rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im, hx, hy]
    linear_combination hn + (x ^ 2 - 1) * hab
  linarith

/-- The two distances on the Joukowski image sum to the radius plus its reciprocal. -/
theorem joukowski_focus_sum {z : ℂ} (hz : z ≠ 0) :
    ‖(z + z⁻¹) / 2 + 1‖ + ‖(z + z⁻¹) / 2 - 1‖ = ‖z‖ + ‖z‖⁻¹ := by
  have hp : (z + z⁻¹) / 2 + 1 = (z + 1) ^ 2 / (2 * z) := by field_simp; ring
  have hm : (z + z⁻¹) / 2 - 1 = (z - 1) ^ 2 / (2 * z) := by field_simp; ring
  have hn := norm_ne_zero_iff.mpr hz
  rw [hp, hm, norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat,
    ← add_div, parallelogram_law_with_norm ℂ z 1, norm_one, one_pow]
  field_simp

private theorem radius_le_of_sum_inv_le {r s : ℝ} (hr : 0 < r) (hs : 1 < s)
    (h : r + r⁻¹ ≤ s + s⁻¹) : r ≤ s := by
  by_contra! hsr
  have hs0 : 0 < s := by linarith
  have hh : 0 < (r - s) * (r * s - 1) :=
    mul_pos (sub_pos.mpr hsr) (sub_pos.mpr (one_lt_mul_of_lt_of_le (hs.trans hsr) hs.le))
  field_simp at h
  nlinarith only [hh, h]

/-- Every point of the closed ellipse has a nonzero Joukowski preimage with
both its modulus and its reciprocal modulus bounded by the given radius. -/
theorem exists_joukowski_annulus {s : ℝ} (hs : 1 < s) {t : ℂ}
    (hell : (t.re / ((s + s⁻¹) / 2)) ^ 2 + (t.im / ((s - s⁻¹) / 2)) ^ 2 ≤ 1) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ s ∧ ‖z⁻¹‖ ≤ s ∧ t = (z + z⁻¹) / 2 := by
  have hs0 : 0 < s := by linarith
  have ha : 1 ≤ (s + s⁻¹) / 2 := by
    field_simp
    nlinarith [sq_nonneg (s - 1)]
  have hb : 0 < (s - s⁻¹) / 2 := by linarith [(inv_lt_one₀ hs0).mpr hs]
  have hab : ((s + s⁻¹) / 2) ^ 2 - ((s - s⁻¹) / 2) ^ 2 = 1 := by field_simp; ring
  have hf := ellipse_focus_sum_le ha hb hab hell
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 1) (by decide : 0 < 2)
  let z := t + u
  have hprod : z * (t - u) = 1 := by unfold z; linear_combination -hu
  have hz : z ≠ 0 := left_ne_zero_of_mul (hprod ▸ one_ne_zero)
  have he : t = (z + z⁻¹) / 2 := by rw [inv_eq_of_mul_eq_one_right hprod]; unfold z; ring
  rw [he, joukowski_focus_sum hz, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hf
  have hr := norm_pos_iff.mpr hz
  refine ⟨z, hz, radius_le_of_sum_inv_le hr hs hf, ?_, he⟩
  rw [norm_inv]
  apply radius_le_of_sum_inv_le (inv_pos.mpr hr) hs
  rw [inv_inv, add_comm]
  exact hf

/-- The quarter turn by either sign of i changes the sum to a difference
without changing the bounds on the two radii. -/
theorem rotated_joukowski_annulus {s : ℝ} {z : ℂ} (hz : z ≠ 0) (hr : ‖z‖ ≤ s)
    (hi : ‖z⁻¹‖ ≤ s) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let w := (ε : ℂ) * I * z
    w ≠ 0 ∧ ‖w‖ ≤ s ∧ ‖w⁻¹‖ ≤ s ∧ (ε : ℂ) * I * ((z + z⁻¹) / 2) = (w - w⁻¹) / 2 := by
  let c := (ε : ℂ) * I
  have hc : ‖c‖ = 1 := by rcases hε with rfl | rfl <;> simp [c]
  have hci : c⁻¹ = -c := by rcases hε with rfl | rfl <;> simp [c, Complex.inv_I]
  change c * z ≠ 0 ∧ ‖c * z‖ ≤ s ∧ ‖(c * z)⁻¹‖ ≤ s ∧
    c * ((z + z⁻¹) / 2) = (c * z - (c * z)⁻¹) / 2
  have hcn : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
  refine ⟨mul_ne_zero hcn hz, ?_, ?_, ?_⟩
  · rwa [norm_mul, hc, one_mul]
  · rwa [norm_inv, norm_mul, hc, one_mul, ← norm_inv]
  · rw [mul_inv_rev, hci]
    ring

theorem exists_rotated_joukowski_annulus {s : ℝ} (hs : 1 < s) {t : ℂ}
    (hell : (t.re / ((s + s⁻¹) / 2)) ^ 2 + (t.im / ((s - s⁻¹) / 2)) ^ 2 ≤ 1)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ s ∧ ‖w⁻¹‖ ≤ s ∧ (ε : ℂ) * I * t = (w - w⁻¹) / 2 := by
  obtain ⟨z, hz, hr, hi, he⟩ := exists_joukowski_annulus hs hell
  rw [he]
  exact ⟨_, rotated_joukowski_annulus hz hr hi hε⟩

theorem norm_le_of_joukowski_ellipse {s : ℝ} (hs : 1 < s) {t : ℂ}
    (hell : (t.re / ((s + s⁻¹) / 2)) ^ 2 + (t.im / ((s - s⁻¹) / 2)) ^ 2 ≤ 1) :
    ‖t‖ ≤ s := by
  obtain ⟨z, _, hr, hi, he⟩ := exists_joukowski_annulus hs hell
  rw [he, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (norm_add_le _ _).trans (by linarith)

end RSFBase

import Artifact.Article.Fields.Trinomial

/-! # Radial bounds for complex roots of the even-degree trinomial -/

namespace RSF

variable {m : ℕ} {z : ℂ} (hm : 2 ≤ m) (hev : Even m) (hz : z ^ m - z + 2 = 0)
include hm hev hz

theorem root_not_real : z.im ≠ 0 := by
  intro hi
  have he : (z.re : ℂ) = z := Complex.ext rfl hi.symm
  have h : z.re ^ m - z.re + 2 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [he]
    exact hz
  have hx : 1 ≤ z.re := by linarith [hev.pow_nonneg z.re]
  linarith [pow_le_pow_right₀ hx (show 1 ≤ m by omega), pow_one z.re]

theorem root_pow_norm_lt_four : ‖z‖ ^ m < 4 := by
  have he : z ^ m = z - 2 := by linear_combination hz
  have hpow : ‖z‖ ^ m = ‖z - 2‖ := by rw [← norm_pow, he]
  have hle : ‖z‖ ^ m ≤ ‖z‖ + 2 := by
    rw [hpow, ← Complex.norm_two]
    exact norm_sub_le z 2
  have h2 : ‖z‖ ≤ 2 := by
    have h := (pow_le_pow_right₀ (norm_root_gt_one hz).le hm).trans hle
    nlinarith [norm_nonneg z]
  have hr := (abs_lt.mp (Complex.abs_re_lt_norm.mpr (root_not_real hm hev hz))).1
  have hs : ‖z - 2‖ ^ 2 = ‖z‖ ^ 2 + 4 - 4 * z.re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    norm_num
    ring
  rw [hpow]
  nlinarith [norm_nonneg z]

/-- In particular the radius lies in the open annulus from the paper. -/
theorem root_radius :
    1 < ‖z‖ ∧ ‖z‖ < (4 : ℝ) ^ ((1 : ℝ) / m) := by
  refine ⟨norm_root_gt_one hz, ?_⟩
  rw [one_div]
  by_contra! h
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _) h m
  rw [Real.rpow_inv_natCast_pow (by norm_num) (by omega)] at hp
  exact (root_pow_norm_lt_four hm hev hz).not_ge hp

end RSF

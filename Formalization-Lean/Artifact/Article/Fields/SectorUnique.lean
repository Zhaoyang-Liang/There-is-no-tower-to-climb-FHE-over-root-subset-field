import Artifact.Article.Fields.RootAngles
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniqueness in each root sector by a contraction for degrees at least four -/

namespace RSF
open Complex Metric

private theorem norm_le_three_halves {m : ℕ} (hm : 4 ≤ m) {z : ℂ}
    (hz : ‖z‖ ^ m < 4) : ‖z‖ ≤ 3 / 2 := by
  by_contra! h
  have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) h.le 4
  have h₂ := pow_le_pow_right₀ (show 1 ≤ ‖z‖ by linarith) hm
  linarith

/-- For a prescribed center ω, the fixed-point map is Lipschitz with constant
3/4 on the closed disk of radius 3/2. -/
theorem sector_contraction {m : ℕ} (hm : 4 ≤ m) {ω : ℂ} (hω : ω ^ m = -1)
    {z w : ℂ} (hz : ‖z‖ ≤ 3 / 2) (hw : ‖w‖ ≤ 3 / 2) :
    ‖ω * exp (log (2 - z) / m) - ω * exp (log (2 - w) / m)‖ ≤ (3 / 4) * ‖z - w‖ := by
  let f (x : ℂ) := ω * exp (log (2 - x) / m)
  let f' (x : ℂ) := ω * (exp (log (2 - x) / m) * (-1 / (2 - x) / m))
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    _ _ (convex_closedBall (0 : ℂ) (3 / 2)) (by simpa using hw) (by simpa using hz)
  · intro x hx
    have hx' : ‖x‖ ≤ 3 / 2 := by simpa using hx
    have hs : 2 - x ∈ slitPlane := by
      apply mem_slitPlane_iff.mpr
      left
      norm_num
      linarith [re_le_norm x]
    exact (((((hasDerivAt_id' x).const_sub 2).clog hs).div_const m).cexp.const_mul
      ω).hasDerivWithinAt
  · intro x hx
    have hx' : ‖x‖ ≤ 3 / 2 := by simpa using hx
    have hlow : 1 / 2 ≤ ‖2 - x‖ := by
      have h := norm_sub_norm_le (2 : ℂ) x
      rw [Complex.norm_two] at h
      linarith
    have hpos : 0 < ‖2 - x‖ := by linarith
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hb : ‖f x‖ ≤ 3 / 2 := by
      apply norm_le_three_halves hm
      unfold f
      rw [← norm_pow, mul_pow, hω, ← exp_nat_mul,
        mul_div_cancel₀ _ hm0, exp_log (norm_pos_iff.mp hpos), neg_one_mul, norm_neg]
      have h := norm_sub_le (2 : ℂ) x
      rw [Complex.norm_two] at h
      linarith
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hd : 1 / ‖2 - x‖ / m ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < m), div_le_iff₀ hpos]
      nlinarith
    unfold f'
    rw [← mul_assoc, norm_mul, norm_div, norm_div, norm_neg, norm_one, norm_natCast]
    exact (mul_le_mul hb hd (by positivity) (by norm_num)).trans (by norm_num)

/-- The sector assignment is injective on the roots of the even-degree trinomial
as soon as the degree is at least four. -/
theorem sectorCenter_injective_of_four_le {m : ℕ} (hm : 4 ≤ m) (hev : Even m)
    {z w : ℂ} (hz : z ^ m - z + 2 = 0) (hw : w ^ m - w + 2 = 0)
    (he : sectorCenter m z = sectorCenter m w) : z = w := by
  have hm2 : 2 ≤ m := by omega
  have h := sector_contraction hm (sectorCenter_pow hm2 hev hz)
    (norm_le_three_halves hm (root_pow_norm_lt_four hm2 hev hz))
    (norm_le_three_halves hm (root_pow_norm_lt_four hm2 hev hw))
  rw [← root_exp_sector m z, he, ← root_exp_sector m w] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z - w)]))

end RSF

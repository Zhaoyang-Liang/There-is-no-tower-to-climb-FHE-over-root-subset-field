import Artifact.Support.Analysis.Joukowski

/-! # The two complex rectangles used for polynomial evaluation -/

namespace RSF
open RSFBase Complex

private theorem ellipse_of_corner {a b X Y : ℝ} {t : ℂ}
    (hre : |t.re| ≤ X) (him : |t.im| ≤ Y) (hc : (X / a) ^ 2 + (Y / b) ^ 2 < 1) :
    (t.re / a) ^ 2 + (t.im / b) ^ 2 < 1 := by
  refine lt_of_le_of_lt (add_le_add ?_ ?_) hc
  · rw [sq_le_sq, abs_div, abs_div]
    exact div_le_div_of_nonneg_right (hre.trans (le_abs_self X)) (abs_nonneg _)
  · rw [sq_le_sq, abs_div, abs_div]
    exact div_le_div_of_nonneg_right (him.trans (le_abs_self Y)) (abs_nonneg _)

/-- Exact rational comparisons at the extremal corner for each value of J. -/
theorem eval_rectangle_ellipse {J : ℝ} (hJ : J = 800 ∨ J = 850) {t : ℂ}
    (hre : |t.re| ≤ (J + 1 / 8) / (J + 2) + 1 / 2 ^ 24) (him : |t.im| ≤ 1 / 2 ^ 24) :
    let s : ℝ := 1 + 32 / 2 ^ 24
    (t.re / ((s + s⁻¹) / 2)) ^ 2 + (t.im / ((s - s⁻¹) / 2)) ^ 2 < 1 := by
  intro s
  refine ellipse_of_corner hre him ?_
  rcases hJ with rfl | rfl <;> norm_num [s]

theorem eval_rectangle_norm_le {J : ℝ} (hJ : J = 800 ∨ J = 850) {t : ℂ}
    (hre : |t.re| ≤ (J + 1 / 8) / (J + 2) + 1 / 2 ^ 24) (him : |t.im| ≤ 1 / 2 ^ 24) :
    ‖t‖ ≤ 1 + 32 / 2 ^ 24 :=
  norm_le_of_joukowski_ellipse (by norm_num) (eval_rectangle_ellipse hJ hre him).le

/-- Uniform bounds on t and both radii of the rotated parameter w. -/
theorem eval_rectangle_annulus {J : ℝ} (hJ : J = 800 ∨ J = 850) {t : ℂ}
    (hre : |t.re| ≤ (J + 1 / 8) / (J + 2) + 1 / 2 ^ 24) (him : |t.im| ≤ 1 / 2 ^ 24)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let s : ℝ := 1 + 32 / 2 ^ 24
    ‖t‖ ≤ s ∧ ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ s ∧ ‖w⁻¹‖ ≤ s ∧
      (ε : ℂ) * I * t = (w - w⁻¹) / 2 :=
  ⟨eval_rectangle_norm_le hJ hre him,
    exists_rotated_joukowski_annulus (by norm_num) (eval_rectangle_ellipse hJ hre him).le hε⟩

end RSF

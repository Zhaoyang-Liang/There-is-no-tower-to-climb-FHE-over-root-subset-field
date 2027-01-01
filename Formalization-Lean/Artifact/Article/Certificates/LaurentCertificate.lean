import Artifact.Support.Analysis.LaurentCertificate
import Artifact.Article.Certificates.ExpTail

/-! # Certified Laurent approximation at a rational frequency -/

namespace RSF
open RSFBase.LaurentVector

abbrev pi20Num (J : ℕ) : ℤ := 2 * 314159265358979323846 * ((J : ℤ) + 2)

abbrev pi20Den : ℤ := 64 * 10 ^ 20

theorem pi20Num_div_den (J : ℕ) :
    (pi20Num J : ℝ) / pi20Den = taylorOmega J roundedPi20 := by
  unfold pi20Num pi20Den taylorOmega roundedPi20
  push_cast
  ring

/-- Two integer inequalities certify a Laurent polynomial with binary scale
2^256. The complex estimate includes the difference from the true frequency. -/
theorem norm_eval_sub_exp_pi_le {J d : ℕ} {c : List ℤ} {w y : ℂ}
    (hJ : J ≤ 850) (hd : d ≤ 511) (hl : c.length ≤ d + 512)
    (hmass : (mass (residual d (pi20Num J) pi20Den c) : ℤ) * (26 * 10 ^ 18) ≤
      pi20Den * 2 ^ 256)
    (hinit : |c.sum - 2 ^ 256| * (26 * 10 ^ 18) ≤ 2 ^ 256)
    (hw : w ≠ 0) (hwr : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hwi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24)
    (he : y = (w - w⁻¹) / 2) (hy : ‖y‖ ≤ 1 + 32 / 2 ^ 24) (hre : |y.re| ≤ 1 / 2 ^ 24) :
    ‖eval d c w / (2 ^ 256 : ℂ) - Complex.exp ((taylorOmega J Real.pi : ℂ) * y)‖ ≤
      (2 : ℝ) / 10 ^ 18 := by
  have hω : 0 ≤ (pi20Num J : ℝ) / pi20Den := by
    rw [pi20Num_div_den]
    unfold taylorOmega roundedPi20
    positivity
  have hω' : (pi20Num J : ℝ) / pi20Den ≤ 84 := by
    rw [pi20Num_div_den]
    exact (taylorOmega_le hJ (sub_nonneg.mp roundedPi20_bounds.1)).trans (by norm_num)
  have h₁ := norm_eval_sub_exp_le_of_certificate hd hl
    (by decide : 0 < pi20Den) (by decide : (0:ℤ) < 2 ^ 256)
    (by decide : (0:ℤ) < 26 * 10 ^ 18) hω hω' hmass hinit hw hwr hwi
  rw [pi20Num_div_den, ← he] at h₁
  simp only [Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at h₁
  have h₂ := norm_exp_sub_exp_pi20_le hJ hy hre
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans (by norm_num))

end RSF

namespace RSF
open RSFBase.LaurentVector

/-- A single annulus parameter supplies both the rotated input and the
certified exponential approximation on the original rectangle. -/
theorem exists_eval_annulus_approx {J d : ℕ} {c : List ℤ} {t : ℂ} {ε : ℝ}
    (hJ : J = 800 ∨ J = 850) (hd : d ≤ 511) (hl : c.length ≤ d + 512)
    (hmass : (mass (residual d (pi20Num J) pi20Den c) : ℤ) * (26 * 10 ^ 18) ≤
      pi20Den * 2 ^ 256)
    (hinit : |c.sum - 2 ^ 256| * (26 * 10 ^ 18) ≤ 2 ^ 256)
    (hre : |t.re| ≤ ((J : ℝ) + 1 / 8) / ((J : ℝ) + 2) + 1 / 2 ^ 24)
    (him : |t.im| ≤ 1 / 2 ^ 24) (hε : ε = 1 ∨ ε = -1) :
    let y := (ε : ℂ) * Complex.I * t
    let s : ℝ := 1 + 32 / 2 ^ 24
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ s ∧ ‖w⁻¹‖ ≤ s ∧ y = (w - w⁻¹) / 2 ∧
      ‖eval d c w / (2 ^ 256 : ℂ) - Complex.exp ((taylorOmega J Real.pi : ℂ) * y)‖ ≤
        (2 : ℝ) / 10 ^ 18 := by
  have hJ' : (J : ℝ) = 800 ∨ (J : ℝ) = 850 := by exact_mod_cast hJ
  obtain ⟨hy, hyr⟩ := eval_rectangle_rotated hJ' hre him hε
  obtain ⟨_, w, hw, hwr, hwi, he⟩ := eval_rectangle_annulus hJ' hre him hε
  exact ⟨w, hw, hwr, hwi, he,
    norm_eval_sub_exp_pi_le (by omega) hd hl hmass hinit hw hwr hwi he hy hyr⟩

end RSF

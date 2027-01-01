import Artifact.Support.Analysis.PowerError
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # Six squarings for the scalar exponential approximation

The first row requires a tighter initial estimate than its displayed
rounded bound. The two level counts at J = 800 for m = 74 share one bound.
-/

namespace RSF
open RSFBase

variable {F z t : ℂ} {ε : ℝ}

/-- The first parameter set uses the sharper frequency ceiling 79. -/
theorem pow64_error_rs64 (hz : |z.re| ≤ 79 / 2 ^ 24)
    (hF : ‖F - Complex.exp z‖ ≤ 373014327 / 10 ^ 20) :
    ‖F ^ 64 - Complex.exp (64 * z)‖ ≤ 2388 / 10 ^ 13 := by
  have h := norm_pow_sub_exp_le hz (by norm_num) hF 64
  rw [Nat.cast_ofNat] at h
  exact h.trans (by norm_num)

theorem pow64_error_rs74 (hz : |z.re| ≤ 84 / 2 ^ 24)
    (hF : ‖F - Complex.exp z‖ ≤ 3552 / 10 ^ 15) :
    ‖F ^ 64 - Complex.exp (64 * z)‖ ≤ 2274 / 10 ^ 13 := by
  have h := norm_pow_sub_exp_le hz (by norm_num) hF 64
  rw [Nat.cast_ofNat] at h
  exact h.trans (by norm_num)

theorem pow64_error_j850 (hz : |z.re| ≤ 84 / 2 ^ 24)
    (hF : ‖F - Complex.exp z‖ ≤ 7952 / 10 ^ 14) :
    ‖F ^ 64 - Complex.exp (64 * z)‖ ≤ 5091 / 10 ^ 12 := by
  have h := norm_pow_sub_exp_le hz (by norm_num) hF 64
  rw [Nat.cast_ofNat] at h
  exact h.trans (by norm_num)

/-- The rectangle controls the real part of the complex exponent for
either sign of the imaginary input. -/
theorem evalPower_real_bound {ω a : ℝ} (hω : |ω| ≤ a) (hε : ε = 1 ∨ ε = -1)
    (ht : |t.im| ≤ 1 / 2 ^ 24) :
    |((ω : ℂ) * ((ε : ℂ) * Complex.I * t)).re| ≤ a / 2 ^ 24 := by
  have hs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have he : ((ω : ℂ) * ((ε : ℂ) * Complex.I * t)).re = ω * (-(ε * t.im)) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [he, abs_mul, abs_neg, abs_mul, hs, one_mul]
  exact (mul_le_mul hω ht (abs_nonneg _) ((abs_nonneg _).trans hω)).trans_eq (by ring)

theorem evalPower_phase (ω ε : ℝ) (t : ℂ) :
    64 * (((ω / 64 : ℝ) : ℂ) * ((ε : ℂ) * Complex.I * t)) =
      (ε : ℂ) * Complex.I * (ω : ℂ) * t := by
  push_cast
  ring

theorem evalPower_omega800 : |2 * Real.pi * ((800 : ℝ) + 2) / 64| ≤ 79 := by
  rw [abs_of_nonneg (by positivity)]
  linarith only [Real.pi_lt_d4]

theorem evalPower_omega850 : |2 * Real.pi * ((850 : ℝ) + 2) / 64| ≤ 84 := by
  rw [abs_of_nonneg (by positivity)]
  linarith only [Real.pi_lt_d4]

theorem evalPower_rs64 (hε : ε = 1 ∨ ε = -1) (ht : |t.im| ≤ 1 / 2 ^ 24)
    (hF : ‖F - Complex.exp (((2 * Real.pi * ((800 : ℝ) + 2) / 64 : ℝ) : ℂ) *
      ((ε : ℂ) * Complex.I * t))‖ ≤ 373014327 / 10 ^ 20) :
    ‖F ^ 64 - Complex.exp ((ε : ℂ) * Complex.I *
      ((2 * Real.pi * ((800 : ℝ) + 2) : ℝ) : ℂ) * t)‖ ≤ 2388 / 10 ^ 13 := by
  rw [← evalPower_phase]
  exact pow64_error_rs64 (evalPower_real_bound evalPower_omega800 hε ht) hF

theorem evalPower_rs74 (hε : ε = 1 ∨ ε = -1) (ht : |t.im| ≤ 1 / 2 ^ 24)
    (hF : ‖F - Complex.exp (((2 * Real.pi * ((800 : ℝ) + 2) / 64 : ℝ) : ℂ) *
      ((ε : ℂ) * Complex.I * t))‖ ≤ 3552 / 10 ^ 15) :
    ‖F ^ 64 - Complex.exp ((ε : ℂ) * Complex.I *
      ((2 * Real.pi * ((800 : ℝ) + 2) : ℝ) : ℂ) * t)‖ ≤ 2274 / 10 ^ 13 := by
  rw [← evalPower_phase]
  exact pow64_error_rs74
    (evalPower_real_bound (evalPower_omega800.trans (by norm_num : (79 : ℝ) ≤ 84)) hε ht) hF

theorem evalPower_j850 (hε : ε = 1 ∨ ε = -1) (ht : |t.im| ≤ 1 / 2 ^ 24)
    (hF : ‖F - Complex.exp (((2 * Real.pi * ((850 : ℝ) + 2) / 64 : ℝ) : ℂ) *
      ((ε : ℂ) * Complex.I * t))‖ ≤ 7952 / 10 ^ 14) :
    ‖F ^ 64 - Complex.exp ((ε : ℂ) * Complex.I *
      ((2 * Real.pi * ((850 : ℝ) + 2) : ℝ) : ℂ) * t)‖ ≤ 5091 / 10 ^ 12 := by
  rw [← evalPower_phase]
  exact pow64_error_j850 (evalPower_real_bound evalPower_omega850 hε ht) hF

end RSF

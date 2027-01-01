import Artifact.Article.Certificates.EvalEllipse
import Artifact.Support.Analysis.ExpTail
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Uniform degree-360 Taylor estimate and rounded frequency -/

noncomputable section
namespace RSF
open RSFBase

/-- Clearing the positive denominators leaves a single integer comparison. -/
private theorem taylor360_numeric :
    (84 : ℝ) ^ 361 / (((361 : ℕ).factorial : ℝ) * (1 - 84 / ((361 : ℕ) + (1 : ℝ)))) ≤
      1 / 10 ^ 30 := by
  have hf : 0 < ((361 : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hq : (1 : ℝ) - 84 / ((361 : ℕ) + (1 : ℝ)) = 278 / 362 := by norm_num
  rw [hq, div_le_div_iff₀ (mul_pos hf (by norm_num)) (by norm_num), one_mul,
    ← mul_div_assoc, le_div_iff₀ (by norm_num)]
  have h : (84 : ℕ) ^ 361 * 10 ^ 30 * 362 ≤ (361 : ℕ).factorial * 278 := by decide +kernel
  exact_mod_cast h

theorem norm_exp_sub_taylor360_le {z : ℂ} (hz : ‖z‖ ≤ 84) :
    ‖Complex.exp z - ∑ i ∈ Finset.range 361, z ^ i / (i.factorial : ℂ)‖ ≤
      (1 : ℝ) / 10 ^ 30 :=
  (norm_exp_sub_taylor_le 361 hz (by norm_num)).trans taylor360_numeric

/-- The rational frequency uses the lower endpoint of the certified
twenty-place enclosure of π. -/
abbrev roundedPi20 : ℝ := 314159265358979323846 / 10 ^ 20

abbrev taylorOmega (J : ℕ) (p : ℝ) : ℝ := 2 * p * ((J : ℝ) + 2) / 64

theorem roundedPi20_bounds :
    0 ≤ Real.pi - roundedPi20 ∧ Real.pi - roundedPi20 ≤ 1 / 10 ^ 20 := by
  unfold roundedPi20
  constructor
  · linarith only [Real.pi_gt_d20]
  · linarith only [Real.pi_lt_d20]

variable {J : ℕ} {y : ℂ}

theorem taylorOmega_le (hJ : J ≤ 850) {p : ℝ} (hp : p ≤ Real.pi) :
    taylorOmega J p ≤ 2 * 3.15 * (850 + 2) / 64 := by
  have hπ := hp.trans Real.pi_lt_d2.le
  have hj : (J : ℝ) ≤ 850 := by exact_mod_cast hJ
  unfold taylorOmega
  gcongr

/-- Uniform disk for both choices of J, and for any smaller nonnegative
frequency parameter. -/
theorem norm_omega_mul_le_of_le_pi (hJ : J ≤ 850) {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ Real.pi)
    (hy : ‖y‖ ≤ 1 + 32 / 2 ^ 24) :
    ‖(taylorOmega J p : ℂ) * y‖ ≤ 84 := by
  have hw : 0 ≤ taylorOmega J p := by unfold taylorOmega; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  exact (mul_le_mul (taylorOmega_le hJ hp) hy (norm_nonneg y) (by norm_num)).trans (by norm_num)

theorem norm_omega_mul_le (hJ : J ≤ 850) (hy : ‖y‖ ≤ 1 + 32 / 2 ^ 24) :
    ‖(taylorOmega J Real.pi : ℂ) * y‖ ≤ 84 :=
  norm_omega_mul_le_of_le_pi hJ Real.pi_pos.le le_rfl hy

theorem taylorOmega_sub_rounded (hJ : J ≤ 850) :
    0 ≤ taylorOmega J Real.pi - taylorOmega J roundedPi20 ∧
    taylorOmega J Real.pi - taylorOmega J roundedPi20 ≤ 27 / 10 ^ 20 := by
  have he : taylorOmega J Real.pi - taylorOmega J roundedPi20 =
      2 * (Real.pi - roundedPi20) * ((J : ℝ) + 2) / 64 := by unfold taylorOmega; ring
  rw [he]
  obtain ⟨h₀, hπ⟩ := roundedPi20_bounds
  have hj : (J : ℝ) ≤ 850 := by exact_mod_cast hJ
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (2 : ℝ) * (1 / 10 ^ 20) * (850 + 2) / 64 := by gcongr
    _ ≤ _ := by norm_num

/-- The extra real-part hypothesis keeps the exponential uniformly bounded
even when the imaginary component is close to the edge of the disk. -/
theorem norm_exp_sub_exp_pi20_le (hJ : J ≤ 850) (hy : ‖y‖ ≤ 1 + 32 / 2 ^ 24)
    (hre : |y.re| ≤ 1 / 2 ^ 24) :
    ‖Complex.exp ((taylorOmega J Real.pi : ℂ) * y) -
      Complex.exp ((taylorOmega J roundedPi20 : ℂ) * y)‖ ≤ (9 : ℝ) / 10 ^ 19 := by
  let w := taylorOmega J Real.pi
  let u := taylorOmega J roundedPi20
  have hu : 0 ≤ u := by unfold u taylorOmega roundedPi20; positivity
  have hu' : u ≤ 84 := (taylorOmega_le hJ (sub_nonneg.mp roundedPi20_bounds.1)).trans (by norm_num)
  have hsmall : ((u : ℂ) * y).re ≤ 1 / 3 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc
      _ ≤ u * (1 / 2 ^ 24) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hre) hu
      _ ≤ 84 * ((1 : ℝ) / 2 ^ 24) := mul_le_mul_of_nonneg_right hu' (by norm_num)
      _ ≤ _ := by norm_num
  have hd : ‖(w : ℂ) * y - (u : ℂ) * y‖ ≤ (3 : ℝ) / 10 ^ 19 := by
    obtain ⟨h₀, h₁⟩ := taylorOmega_sub_rounded hJ
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
    exact (mul_le_mul h₁ hy (norm_nonneg y) (by norm_num)).trans (by norm_num)
  refine (norm_exp_sub_exp_le_of_re_le (hd.trans (by norm_num)) hsmall
    (by norm_num) (by norm_num)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
    (by norm_num : (0:ℝ) ≤ 1 / (1 - 1 / 3))).trans (by norm_num)

/-- Both the frequency rounding and the entire Taylor tail are included.
The same certified bound covers J = 800 and J = 850. -/
theorem norm_exp_sub_taylor360_pi20_le (hJ : J ≤ 850) (hy : ‖y‖ ≤ 1 + 32 / 2 ^ 24)
    (hre : |y.re| ≤ 1 / 2 ^ 24) :
    ‖Complex.exp ((taylorOmega J Real.pi : ℂ) * y) -
      ∑ i ∈ Finset.range 361, ((taylorOmega J roundedPi20 : ℂ) * y) ^ i /
        (i.factorial : ℂ)‖ ≤ (1 : ℝ) / 10 ^ 18 := by
  have h := norm_omega_mul_le_of_le_pi hJ (by unfold roundedPi20; positivity)
    (sub_nonneg.mp roundedPi20_bounds.1) hy
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (norm_exp_sub_exp_pi20_le hJ hy hre)
      (norm_exp_sub_taylor360_le h)).trans (by norm_num))

end RSF

/-! # The rounded Taylor estimate on the actual complex rectangles -/

namespace RSF
open Complex

theorem eval_rectangle_rotated {J : ℝ} (hJ : J = 800 ∨ J = 850) {t : ℂ}
    (hre : |t.re| ≤ (J + 1 / 8) / (J + 2) + 1 / 2 ^ 24) (him : |t.im| ≤ 1 / 2 ^ 24)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let y := (ε : ℂ) * I * t
    ‖y‖ ≤ 1 + 32 / 2 ^ 24 ∧ |y.re| ≤ 1 / 2 ^ 24 := by
  intro y
  have ht := eval_rectangle_norm_le hJ hre him
  have ha : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  constructor
  · simpa only [y, norm_mul, norm_real, Real.norm_eq_abs, ha, norm_I, one_mul] using ht
  · simpa only [y, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      add_zero, sub_zero, zero_mul, zero_sub, abs_neg, abs_mul, ha, one_mul] using him

/-- The signed rotations and both values of J use the same Taylor estimate. -/
theorem norm_exp_sub_taylor360_rectangle {J : ℝ} (hJ : J = 800 ∨ J = 850) {t : ℂ}
    (hre : |t.re| ≤ (J + 1 / 8) / (J + 2) + 1 / 2 ^ 24) (him : |t.im| ≤ 1 / 2 ^ 24)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let y := (ε : ℂ) * I * t
    let w : ℝ := 2 * Real.pi * (J + 2) / 64
    let w₀ : ℝ := 2 * roundedPi20 * (J + 2) / 64
    ‖Complex.exp ((w : ℂ) * y) - ∑ i ∈ Finset.range 361,
      ((w₀ : ℂ) * y) ^ i / (i.factorial : ℂ)‖ ≤ (1 : ℝ) / 10 ^ 18 := by
  obtain ⟨hy, hr⟩ := eval_rectangle_rotated hJ hre him hε
  obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n ≤ 850 ∧ J = (n : ℝ) := by
    rcases hJ with rfl | rfl
    · exact ⟨800, by decide, by norm_num⟩
    · exact ⟨850, by decide, by norm_num⟩
  exact norm_exp_sub_taylor360_pi20_le hn hy hr

end RSF

import Artifact.Support.Analysis.GaussianArea
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Normalization of the two-sided Gaussian comparison

We use uniforms on [-1,1], of variance 1/3. The central probability
is compared with the standard Gaussian at √3 times the threshold.
-/

noncomputable section
namespace RSFBase.UniformTail
open Real MeasureTheory ProbabilityTheory Set

def C : ℝ := 1.34512
def E (x : ℝ) := exp (-(3*x^2/2))
def D (x : ℝ) := ∫ u in (0:ℝ)..x, E u
def K := C * √(6/π)
def cap (x : ℝ) := 1 - C + K * D x

theorem C_ge_one : 1 ≤ C := by norm_num [C]
theorem K_pos : 0 < K := by unfold K C; positivity
theorem E_pos (x : ℝ) : 0 < E x := exp_pos _
theorem E_cont : Continuous E := by unfold E; fun_prop
theorem E_neg (x : ℝ) : E (-x) = E x := by simp [E]
theorem E_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : E y ≤ E x :=
  exp_le_exp.mpr (by nlinarith)
theorem D_deriv (x : ℝ) : HasDerivAt D (E x) x :=
  intervalIntegral.integral_hasDerivAt_right (E_cont.intervalIntegrable _ _)
    E_cont.stronglyMeasurable.stronglyMeasurableAtFilter E_cont.continuousAt
theorem D_cont : Continuous D := continuous_iff_continuousAt.mpr fun x => (D_deriv x).continuousAt
theorem D_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ D x :=
  intervalIntegral.integral_nonneg hx fun u _ => (E_pos u).le

/-- Upper tangent to the central integral anywhere on the positive half-line. -/
theorem tangent {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    D x ≤ D r + (x-r)*E r := by
  rcases le_total r x with h | h
  · have ht := intervalIntegral.integral_mono_on (μ := volume) h (E_cont.intervalIntegrable _ _)
      (intervalIntegrable_const (c := E r)) (fun u hu => E_anti hr hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_interval_sub_left
      (a := 0) (E_cont.intervalIntegrable _ _) (E_cont.intervalIntegrable _ _)] at ht
    unfold D
    linarith
  · have ht := intervalIntegral.integral_mono_on (μ := volume) h
      (intervalIntegrable_const (c := E r)) (E_cont.intervalIntegrable _ _)
      (fun u hu => E_anti (hx.trans hu.1) hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_interval_sub_left
      (a := 0) (E_cont.intervalIntegrable _ _) (E_cont.intervalIntegrable _ _)] at ht
    unfold D
    linarith

def normalTail (x : ℝ) := (gaussianReal 0 1).real {z | x < |z|}

theorem normalTail_nonneg (x : ℝ) : 0 ≤ normalTail x := measureReal_nonneg

theorem normalTail_formula {x : ℝ} (hx : 0 ≤ x) :
    normalTail (√3*x) = 1 - √(6/π) * D x := by
  have hs : {z : ℝ | √3*x < |z|} = (Icc (-(√3*x)) (√3*x))ᶜ := by
    ext z; simp only [mem_ofPred, mem_compl_iff, mem_Icc, ← abs_le, not_le]
  have hpdf (z : ℝ) : gaussianPDFReal 0 1 (√3*z) = (√(2*π))⁻¹ * E z := by
    simp only [gaussianPDFReal, E, NNReal.coe_one, mul_one, sub_zero, mul_pow,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 3), neg_div]
  have he := intervalIntegral.smul_integral_comp_mul_left
    (a := -x) (b := x) (gaussianPDFReal 0 1) (√3)
  simp_rw [hpdf] at he
  rw [smul_eq_mul, intervalIntegral.integral_const_mul, mul_neg] at he
  have hn : (∫ z in -x..x, E z) = 2 * D x := by
    have hh := intervalIntegral.integral_comp_neg (a := 0) (b := x) E
    simp only [E_neg, neg_zero] at hh
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (E_cont.intervalIntegrable _ _) (E_cont.intervalIntegrable _ _), ← hh, two_mul]
    rfl
  have hc : √(6/π) = 2*√3*(√(2*π))⁻¹ := by
    rw [← div_eq_mul_inv, ← sqrt_sq (show 0 ≤ 2 * √3 by positivity), ← sqrt_div (by positivity)]
    congr 1
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  let _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [normalTail, hs, measureReal_compl measurableSet_Icc, probReal_univ, Measure.real_def,
    gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (show -(√3*x) ≤ √3*x by exact neg_le_self (by positivity)), ← he, hn, hc]
  ring

theorem cap_eq {x : ℝ} (hx : 0 ≤ x) : cap x = 1-C*normalTail (√3*x) := by
  rw [cap, normalTail_formula hx, K]
  ring

theorem normalTail_nonpos {x : ℝ} (hx : x ≤ 0) : normalTail x = 1 := by
  rcases hx.eq_or_lt with h | h
  · rw [h, show (0:ℝ) = √3*0 by ring, normalTail_formula (le_refl _)]
    simp [D]
  · have he : {z : ℝ | x < |z|} = univ := Set.eq_univ_of_forall (fun z => h.trans_le (abs_nonneg _))
    rw [normalTail, he, probReal_univ]

end RSFBase.UniformTail

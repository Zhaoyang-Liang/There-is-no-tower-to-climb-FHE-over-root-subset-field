import Artifact.Support.Probability.UniformTail.Exponential

/-! # The sign of the derivative in the Gaussian averaging inequality -/

noncomputable section
namespace RSFBase.UniformTail
open Real MeasureTheory Set
variable {t a : ℝ}

def width (a : ℝ) := √(1-a^2)
def lo (t a : ℝ) := (t-a) / width a
def hi (t a : ℝ) := (t+a) / width a

theorem width_pos (ha : 0 ≤ a) (hb : a < 1) : 0 < width a :=
  sqrt_pos.mpr (by nlinarith)

theorem width_sq (ha : 0 ≤ a) (hb : a < 1) : width a ^ 2 = 1-a^2 :=
  sq_sqrt (by nlinarith)

theorem width_deriv (ha : 0 ≤ a) (hb : a < 1) : HasDerivAt width (-a/width a) a := by
  have h : 0 < 1-a^2 := by nlinarith
  convert! (((hasDerivAt_id' a).pow 2).const_sub 1).sqrt h.ne' using 1
  simp only [width, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem lo_deriv (t : ℝ) (ha : 0 ≤ a) (hb : a < 1) :
    HasDerivAt (lo t) ((a*t-1)/width a^3) a := by
  have w := width_pos ha hb
  convert! ((hasDerivAt_id' a).const_sub t).div (width_deriv ha hb) w.ne' using 1
  field_simp
  rw [width_sq ha hb]
  ring

theorem hi_deriv (t : ℝ) (ha : 0 ≤ a) (hb : a < 1) :
    HasDerivAt (hi t) ((a*t+1)/width a^3) a := by
  have w := width_pos ha hb
  convert! ((hasDerivAt_id' a).const_add t).div (width_deriv ha hb) w.ne' using 1
  field_simp
  rw [width_sq ha hb]
  ring

theorem E_deriv (x : ℝ) : HasDerivAt E (-3*x*E x) x := by
  convert! (((((hasDerivAt_id' x).pow 2).const_mul 3).div_const 2).neg).exp using 1
  simp only [E, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

def gapD (t a : ℝ) :=
  (E (lo t a) - E (hi t a)) / width a - 3*t*(D (hi t a)-D (lo t a))

def gapD' (t a : ℝ) :=
  a/width a^5 * ((3*(a*t)^2+6*(a*t)+a^2+2)*E (hi t a) -
    (3*(a*t)^2-6*(a*t)+a^2+2)*E (lo t a))

theorem gapD_deriv (t : ℝ) (ha : 0 ≤ a) (hb : a < 1) : HasDerivAt (gapD t) (gapD' t a) a := by
  have w := width_pos ha hb
  have h₁ := lo_deriv t ha hb
  have h₂ := hi_deriv t ha hb
  have h₃ := ((E_deriv _).comp a h₁).sub ((E_deriv _).comp a h₂)
  have h₄ := ((D_deriv _).comp a h₂).sub ((D_deriv _).comp a h₁)
  convert! (h₃.div (width_deriv ha hb) w.ne').sub (h₄.const_mul (3*t)) using 1
  simp only [gapD', Pi.sub_apply, Function.comp_apply, lo, hi]
  generalize E ((t-a)/width a) = u
  generalize E ((t+a)/width a) = v
  field_simp
  ring_nf
  simp only [width_sq ha hb]
  ring

theorem gapD'_nonneg (ht : 1 ≤ t) (ha : 0 ≤ a) (hb : a < 1) (h : a*t < 1) :
    0 ≤ gapD' t a := by
  have w := width_pos ha hb
  have he : E (hi t a) = exp (-6*(a*t)/(1-a^2)) * E (lo t a) := by
    rw [E, E, ← exp_add, lo, hi, div_pow, div_pow, width_sq ha hb]
    congr 1
    ring
  rw [gapD', he, ← mul_assoc, ← sub_mul]
  have hx := exp_region ha (le_mul_of_one_le_right ha ht) h
  rw [mul_comm (exp _) _] at hx
  exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hx) (E_pos _).le)

theorem gapD_nonneg (ht : 1 ≤ t) (ha : 0 ≤ a) (hb : a < 1) : 0 ≤ gapD t a := by
  by_cases h : a*t < 1
  · have hm := endpoints (F := gapD t) (F' := gapD' t) ha
      (fun _ hx => gapD_deriv _ hx.1 (hx.2.trans_lt hb))
      (fun x hx => gapD'_nonneg ht hx.1 (hx.2.trans_lt hb)
        ((mul_le_mul_of_nonneg_right hx.2 (by linarith : 0 ≤ t)).trans_lt h))
    simpa [gapD, lo, hi] using hm
  have w := width_pos ha hb
  have h₁ : lo t a ≤ hi t a := div_le_div_of_nonneg_right (by linarith) w.le
  have h₂ : t * width a ≤ lo t a := by
    rw [lo, le_div_iff₀ w, mul_assoc, ← sq, width_sq ha hb]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (not_lt.mp h))]
  have hi' : Continuous (fun u : ℝ => -3*u*E u) :=
    (by fun_prop : Continuous (fun u : ℝ => -3*u)).mul E_cont
  have hin := intervalIntegral.integral_mono_on (μ := volume) h₁
    (hi'.intervalIntegrable _ _) ((E_cont.intervalIntegrable _ _).const_mul (-3*t*width a))
    (fun u hu => mul_le_mul_of_nonneg_right (by linarith [hu.1]) (E_pos u).le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => E_deriv x)
    (hi'.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_interval_sub_left (a := 0)
      (E_cont.intervalIntegrable _ _) (E_cont.intervalIntegrable _ _)] at hin
  rw [gapD, sub_nonneg, le_div_iff₀ w]
  unfold D
  linarith

end RSFBase.UniformTail

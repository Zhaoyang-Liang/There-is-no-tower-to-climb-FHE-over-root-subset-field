import Artifact.Support.Probability.UniformTail.GaussianStep

/-! # Averaging the Gaussian tail over one uniform summand

The change of the mean in the width parameter is evaluated through
an explicit antiderivative, without interchanging a limit and an integral.
-/

noncomputable section
namespace RSFBase.UniformTail
open MeasureTheory Real Set Filter
open scoped Topology

def primitive (x : ℝ) := x*D x + E x/3

theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (D x) x := by
  convert! (((hasDerivAt_id' x).mul (D_deriv x)).add ((E_deriv x).div_const 3)) using 1
  ring

variable {a t : ℝ}

def area (t a : ℝ) := width a * (primitive (hi t a) - primitive (lo t a))
def area' (t a : ℝ) := D (hi t a) + D (lo t a) +
    a/(3*width a) * (E (lo t a) - E (hi t a))

theorem area_deriv (t : ℝ) (ha : 0 ≤ a) (hb : a < 1) :
    HasDerivAt (area t) (area' t a) a := by
  have w := width_pos ha hb
  have h₁ := (primitive_deriv _).comp a (hi_deriv t ha hb)
  have h₂ := (primitive_deriv _).comp a (lo_deriv t ha hb)
  convert! (width_deriv ha hb).mul (h₁.sub h₂) using 1
  simp only [area', Function.comp_apply, Pi.sub_apply, primitive, hi, lo]
  generalize E ((t-a)/width a) = u
  generalize E ((t+a)/width a) = v
  generalize D ((t-a)/width a) = U
  generalize D ((t+a)/width a) = V
  field_simp
  ring_nf
  simp only [width_sq ha hb]
  ring

theorem area_gap (t : ℝ) (ha : 0 ≤ a) (hb : a < 1) :
    area' t a * a - area t a = gapD t a / 3 := by
  have w := width_pos ha hb
  simp only [area', area, gapD, primitive, hi, lo]
  generalize E ((t-a)/width a) = u
  generalize E ((t+a)/width a) = v
  generalize D ((t-a)/width a) = U
  generalize D ((t+a)/width a) = V
  field_simp
  ring_nf
  simp only [width_sq ha hb]
  ring

theorem area_le (ht : 1 ≤ t) (ha : 0 < a) (hb : a < 1) : 2*D t ≤ area t a / a := by
  have hlim := (area_deriv t le_rfl (by norm_num : (0:ℝ) < 1)).tendsto_slope_zero_right
  have hz : area t 0 = 0 := by simp [area, width, hi, lo]
  have h₀ : area' t 0 = 2*D t := by simp [area', hi, lo, width, two_mul]
  simp only [hz, h₀, zero_add, sub_zero, smul_eq_mul, ← div_eq_inv_mul] at hlim
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with b hb' hba
  have h₁ : 0 < b := hb'
  have h₂ : b ≤ a := le_of_lt hba
  apply endpoints (F := fun x => area t x/x)
    (F' := fun x => (area' t x*x-area t x*1)/x^2) h₂
  · intro x hx
    exact (area_deriv t (h₁.le.trans hx.1) (hx.2.trans_lt hb)).div
      (hasDerivAt_id' x) (h₁.trans_le hx.1).ne'
  · intro x hx
    have hp := h₁.le.trans hx.1
    have hlt := hx.2.trans_lt hb
    rw [mul_one, area_gap t hp hlt]
    exact div_nonneg (div_nonneg (gapD_nonneg ht hp hlt) (by norm_num)) (sq_nonneg _)

theorem D_average (ht : 1 ≤ t) (ha : 0 < a) (hb : a < 1) :
    2 * D t ≤ ∫ z in (-1:ℝ)..1, D ((t+a*z)/width a) := by
  have w := width_pos ha.le hb
  have he (z : ℝ) : (t+a*z)/width a = t/width a + a/width a*z := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_mul D (div_pos ha w).ne', smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_deriv x)
      (D_cont.intervalIntegrable _ _)]
  refine (area_le ht ha hb).trans_eq ?_
  rw [area, hi, lo, inv_div, show t/width a + a/width a*(-1) = (t-a)/width a by ring,
    show t/width a + a/width a*1 = (t+a)/width a by ring]
  ring

theorem cap_average (ht : 1 ≤ t) (ha : 0 < a) (hb : a < 1) :
    2 * cap t ≤ ∫ z in (-1:ℝ)..1, cap ((t+a*z)/width a) := by
  have h := mul_le_mul_of_nonneg_left (D_average ht ha hb) K_pos.le
  have hc : Continuous (fun z : ℝ => K * D ((t+a*z)/width a)) :=
    continuous_const.mul (D_cont.comp (by fun_prop : Continuous (fun z => (t+a*z)/width a)))
  simp only [cap]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  linarith

end RSFBase.UniformTail

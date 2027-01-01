import Artifact.Support.Probability.UniformTail.Window
import Mathlib.MeasureTheory.Integral.Prod

/-! # Normalization and variance under uniform convolution

The profile is twice an even probability density. Its integral over the
positive half-line is one, and its second moment there is the variance.
-/

noncomputable section
namespace RSFBase.UniformTail
open MeasureTheory Set Real

structure Profile (f : ℝ → ℝ) (b V : ℝ) : Prop extends Shape f where
  meas : Measurable f
  hb : 0 < b
  support : ∀ x, b < |x| → f x = 0
  total : mass f b = 1
  moment : second f b = V / 3

variable {f : ℝ → ℝ} {a b V x : ℝ}

theorem Profile.full (hf : Profile f b V) (hx : b ≤ x) : mass f x = 1 := by
  rw [← hf.total, ← sub_eq_zero, mass_sub hf.int]
  calc
    _ = ∫ _ in b..x, (0:ℝ) := intervalIntegral.integral_congr_Ioo_of_le hx
      (fun u hu => hf.support u (hu.1.trans_le (le_abs_self u)))
    _ = 0 := by simp

private theorem symmetric_integral {g : ℝ → ℝ} (b : ℝ)
    (hi : ∀ r s, IntervalIntegrable g volume r s) (he : ∀ u, g (-u) = g u) :
    (∫ u in -b..b, g u) = 2 * ∫ u in (0:ℝ)..b, g u := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := b) g
  simp only [he, neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ _), ← h, two_mul]

private theorem Profile.centered (hf : Profile f b V) (z : ℝ) :
    (∫ u in -b..b, (u-z)^2 * f u) = 2*(V/3)+2*z^2 := by
  have hi (r s) : IntervalIntegrable (fun t => t^2 * f t) volume r s :=
    (hf.int _ _).continuousOn_mul (by fun_prop)
  have hj (r s) : IntervalIntegrable (fun t => t * f t) volume r s :=
    (hf.int _ _).continuousOn_mul (by fun_prop)
  have h₁ := intervalIntegral.integral_comp_neg (a := -b) (b := b) (fun u => u * f u)
  simp only [hf.even, neg_mul, neg_neg, intervalIntegral.integral_neg] at h₁
  have h₂ := symmetric_integral b hi (fun u => by simp [hf.even])
  have h₃ := symmetric_integral b hf.int hf.even
  change _ = 2 * second f b at h₂
  change _ = 2 * mass f b at h₃
  rw [hf.moment] at h₂
  rw [hf.total] at h₃
  simp_rw [show ∀ u, (u-z)^2 * f u = u^2*f u + z^2*f u - (2*z)*(u*f u) from
    fun u => by ring]
  rw [intervalIntegral.integral_sub ((hi _ _).add ((hf.int _ _).const_mul _))
    ((hj _ _).const_mul _), intervalIntegral.integral_add (hi _ _) ((hf.int _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h₂, h₃]
  rw [show (∫ u in -b..b, u*f u) = 0 by linarith]
  ring

private theorem Profile.shifted (hf : Profile f b V) (z : ℝ) (hz : z ∈ Icc (-a) a) :
    (∫ u in -(b+a)..b+a, u^2 * f (u+z)) = 2*(V/3)+2*z^2 := by
  have hi (r s) : IntervalIntegrable (fun t => (t-z)^2 * f t) volume r s :=
    (hf.int _ _).continuousOn_mul (by fun_prop)
  have hl : -(b+a)+z ≤ -b := by linarith [hz.2]
  have hr : b ≤ b+a+z := by linarith [hz.1]
  have h₁ : (∫ u in -(b+a)+z..-b, (u-z)^2 * f u) = 0 := by
    conv => rhs; rw [← intervalIntegral.integral_zero (a := -(b+a)+z) (b := -b) (μ := volume)]
    exact intervalIntegral.integral_congr_Ioo_of_le hl (fun u hu => by
      rw [hf.support u (lt_of_lt_of_le (by linarith [hu.2]) (neg_le_abs u)), mul_zero])
  have h₂ : (∫ u in b..b+a+z, (u-z)^2 * f u) = 0 := by
    conv => rhs; rw [← intervalIntegral.integral_zero (a := b) (b := b+a+z) (μ := volume)]
    exact intervalIntegral.integral_congr_Ioo_of_le hr (fun u hu => by
      rw [hf.support u (hu.1.trans_le (le_abs_self u)), mul_zero])
  have h := intervalIntegral.integral_comp_add_right (a := -(b+a)) (b := b+a)
    (fun u => (u-z)^2 * f u) z
  simp only [add_sub_cancel_right] at h
  rw [h, ← intervalIntegral.integral_add_adjacent_intervals (hi _ (-b)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-b) b) (hi _ _), h₁, h₂,
    zero_add, add_zero, hf.centered]

private theorem Profile.integrable_rect (hf : Profile f b V) (a : ℝ) :
    Integrable (Function.uncurry fun u z => u^2 * f (u+z))
      ((volume.restrict (Ioc (-(b+a)) (b+a))).prod (volume.restrict (Ioc (-a) a))) := by
  refine (integrable_const ((b+a)^2 * f 0)).mono' ?_ ?_
  · exact ((measurable_fst.pow_const 2).mul
      (hf.meas.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  change ‖p.1^2 * f (p.1+p.2)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nn _))]
  have ht : |p.1| ≤ b+a := abs_le.mpr ⟨hp.1.1.le,hp.1.2⟩
  apply mul_le_mul (sq_le_sq.mpr (ht.trans (le_abs_self _))) _ (hf.nn _) (sq_nonneg _)
  have h := hf.anti le_rfl (abs_nonneg (p.1+p.2))
  rcases le_total 0 (p.1+p.2) with hp | hp
  · rwa [abs_of_nonneg hp] at h
  · rwa [abs_of_nonpos hp, hf.even] at h

private theorem Profile.window_second (hf : Profile f b V) (ha : 0 < a) :
    second (window a f) (b+a) = (V+a^2)/3 := by
  have hw := hf.window_shape ha
  have hi (r s) : IntervalIntegrable (fun t => t^2 * window a f t) volume r s :=
    (hw.int _ _).continuousOn_mul (by fun_prop)
  have he := symmetric_integral (b+a) hi (fun u => by simp [hw.even])
  change _ = 2 * second (window a f) (b+a) at he
  have hb := hf.hb
  have h₁ : -(b+a) ≤ b+a := by linarith
  have h₂ : -a ≤ a := by linarith
  have hswap :
      (∫ u in -(b+a)..b+a, ∫ z in -a..a, u^2 * f (u+z)) =
      (∫ z in -a..a, ∫ u in -(b+a)..b+a, u^2 * f (u+z)) := by
    simp_rw [intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂]
    exact integral_integral_swap (hf.integrable_rect a)
  have hz (u : ℝ) : u^2 * window a f u = (∫ z in -a..a, u^2 * f (u+z))/(2*a) := by
    rw [window, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left f,
      sub_eq_add_neg, mul_div_assoc]
  have hr : (∫ z in -a..a, ∫ u in -(b+a)..b+a, u^2 * f (u+z)) =
      ∫ z in -a..a, 2*(V/3)+2*z^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h₂]
    exact fun z h => hf.shifted z h
  have hi₂ : IntervalIntegrable (fun z => 2*z^2) volume (-a) a := by
    apply Continuous.intervalIntegrable; fun_prop
  simp_rw [hz] at he
  rw [intervalIntegral.integral_div, hswap, hr, intervalIntegral.integral_add
    intervalIntegrable_const hi₂, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_pow] at he
  norm_num at he
  rw [div_eq_iff (by positivity : 2*a ≠ 0)] at he
  apply mul_left_cancel₀ ha.ne'
  linarith

theorem Profile.window (hf : Profile f b V) (ha : 0 < a) :
    Profile (UniformTail.window a f) (b+a) (V+a^2) := by
  refine ⟨hf.window_shape ha, (hf.window_cont _).measurable, add_pos hf.hb ha, ?_, ?_,
    hf.window_second ha⟩
  · intro x hx
    have he : (∫ u in x-a..x+a, f u) = ∫ _ in x-a..x+a, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro u hu
      apply hf.support
      rcases lt_abs.mp hx with h | h
      · exact lt_of_lt_of_le (by linarith [hu.1]) (le_abs_self u)
      · exact lt_of_lt_of_le (by linarith [hu.2]) (neg_le_abs u)
    simp [UniformTail.window, he]
  · have h : (∫ z in -a..a, mass f (b+a+z)) = ∫ _ in -a..a, (1:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        (fun z hz => hf.full (by linarith [hz.1]))
    rw [hf.window_mass, h, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      div_eq_iff (by positivity)]
    ring

end RSFBase.UniformTail

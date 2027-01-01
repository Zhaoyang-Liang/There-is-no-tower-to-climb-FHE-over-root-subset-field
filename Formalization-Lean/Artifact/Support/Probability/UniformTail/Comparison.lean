import Artifact.Support.Probability.UniformTail.Averaging
import Artifact.Support.Probability.UniformTail.Moment
import Artifact.Support.Probability.UniformTail.Small

/-! # Sharp Gaussian comparison for successive uniform averages

We normalize the second moment for the small-threshold argument.
For larger thresholds, adding a uniform term uses the Gaussian averaging
inequality, with all scales retained explicitly.
-/

noncomputable section
namespace RSFBase.UniformTail
open Real MeasureTheory Set

variable {f : ℝ → ℝ} {a b V s t : ℝ}

private theorem Shape.scaled (hf : Shape f) (hs : 0 < s) :
    Shape (fun u => s * f (s*u)) := by
  refine ⟨fun u => mul_nonneg hs.le (hf.nn _), fun u => by rw [mul_neg, hf.even],
    ?_, ?_, ?_⟩
  · intro x y d hxy hd
    dsimp only
    rw [mul_add, mul_add, mul_mul_mul_comm, mul_mul_mul_comm s (f (s*x+s*d))]
    exact mul_le_mul_of_nonneg_left
      (hf.shift (mul_le_mul_of_nonneg_left hxy hs.le) (mul_nonneg hs.le hd)) (by positivity)
  · intro z hz hp
    have hg := hf.reg (s*z) (mul_nonneg hs.le hz) (pos_of_mul_pos_right hp hs.le)
    exact continuousOn_const.mul (hg.comp (continuous_const.mul continuous_id).continuousOn
      fun u hu => ⟨mul_nonneg hs.le hu.1, mul_le_mul_of_nonneg_left hu.2 hs.le⟩)
  · intro r t
    apply IntervalIntegrable.const_mul
    simpa only [mul_div_cancel_left₀ _ hs.ne'] using
      (hf.int (s*r) (s*t)).comp_mul_left (c := s)

private theorem scale_mass (hs : 0 < s) (f : ℝ → ℝ) (x : ℝ) :
    mass (fun u => s * f (s*u)) (x/s) = mass f x := by
  rw [mass, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_div_cancel₀ _ hs.ne', mass]

private theorem scale_second (hs : 0 < s) (f : ℝ → ℝ) (x : ℝ) :
    s^2 * second (fun u => s * f (s*u)) (x/s) = second f x := by
  rw [second, ← intervalIntegral.integral_const_mul]
  simp_rw [show ∀ u, s^2 * (u^2 * (s * f (s*u))) = s*((s*u)^2 * f (s*u)) from
    fun u => by ring]
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left (fun u => u^2*f u), mul_zero,
    mul_div_cancel₀ _ hs.ne', second]

theorem Profile.small (hf : Profile f b V) (hv : 0 < V)
    (ht : 0 ≤ t) (ht' : t ≤ √V) : cap (t/√V) ≤ mass f t := by
  have hs := sqrt_pos.mpr hv
  rw [← scale_mass hs f t]
  apply (hf.scaled hs).small (div_pos hf.hb hs) ((scale_mass hs f b).trans hf.total)
    _ (by positivity) ((div_le_one hs).mpr ht')
  apply le_of_mul_le_mul_left _ (show 0 < (√V)^2 by positivity)
  rw [scale_second hs, hf.moment, sq_sqrt hv.le]
  exact le_of_eq (by ring)

structure Compared (f : ℝ → ℝ) (b V : ℝ) : Prop extends Profile f b V where
  hv : 0 < V
  bound : ∀ t, 0 ≤ t → cap (t/√V) ≤ mass f t

theorem cap_cont : Continuous cap :=
  continuous_const.add (continuous_const.mul D_cont)

theorem Shape.window_average (hf : Shape f) (ha : 0 < a) (t : ℝ) :
    2 * mass (window a f) t = ∫ z in (-1:ℝ)..1, mass f (t+a*z) := by
  have h := intervalIntegral.integral_comp_mul_left
    (a := -1) (b := 1) (fun z => mass f (t+z)) ha.ne'
  rw [h, mul_neg_one, mul_one, smul_eq_mul, hf.window_mass]
  field_simp

private theorem width_ratio (hv : 0 < V) (a : ℝ) :
    width (a/√(V+a^2)) = √V/√(V+a^2) := by
  rw [width, ← sqrt_div hv.le, div_pow, sq_sqrt (by positivity : 0 ≤ V+a^2)]
  congr 1
  field_simp
  ring

theorem Compared.window (hf : Compared f b V) (ha : 0 < a) :
    Compared (UniformTail.window a f) (b+a) (V+a^2) := by
  have hv := hf.hv
  have hs : 0 < √(V+a^2) := by positivity
  have h₁ : a < √(V+a^2) := by nlinarith [sq_sqrt (by positivity : 0 ≤ V+a^2)]
  refine ⟨hf.toProfile.window ha, by positivity, fun t ht => ?_⟩
  rcases le_total t (√(V+a^2)) with h | h
  · exact (hf.toProfile.window ha).small (by positivity) ht h
  have hg := cap_average ((one_le_div hs).mpr h) (div_pos ha hs) ((div_lt_one hs).mpr h₁)
  rw [width_ratio hv] at hg
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [hf.window_average ha]
  refine hg.trans (intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_)
  · exact (cap_cont.comp (by fun_prop)).intervalIntegrable _ _
  · have hc : Continuous (mass f) := intervalIntegral.continuous_primitive hf.int 0
    exact (hc.comp (by fun_prop)).intervalIntegrable _ _
  · intro z hz
    rw [show (t/√(V+a^2)+a/√(V+a^2)*z)/(√V/√(V+a^2)) =
      (t+a*z)/√V by field_simp]
    exact hf.bound _ (by nlinarith [hz.1])

end RSFBase.UniformTail

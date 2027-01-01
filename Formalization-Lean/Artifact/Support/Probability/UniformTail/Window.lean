import Artifact.Support.Probability.UniformTail.Localization

/-! # Sliding a uniform window preserves the four-point inequality

For overlapping windows, split both integrals into the common part
and the two disjoint ends. Zero densities need no division.
-/

noncomputable section
namespace RSFBase.UniformTail
open MeasureTheory Set Real

def window (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (∫ y in x-a..x+a, f y)/(2*a)

variable {a b d : ℝ} {f : ℝ → ℝ}

private theorem disjoint_windows (hf : Shape f) (hd : 0 ≤ d)
    {x y u v : ℝ} (h₁ : x ≤ y) (h₂ : y ≤ u) (h₃ : u ≤ v) :
    (∫ t in x..y, f t) * (∫ t in u..v, f (t+d)) ≤
      (∫ t in x..y, f (t+d)) * (∫ t in u..v, f t) := by
  have hi (r s) : IntervalIntegrable (fun t => f (t+d)) volume r s :=
    by simpa using (hf.int (r+d) (s+d)).comp_add_right d
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on h₁ ((hf.int _ _).mul_const _) ((hi _ _).mul_const _)
    (fun t ht => ?_)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on h₃ ((hi _ _).const_mul _) ((hf.int _ _).const_mul _)
    (fun r hr => hf.shift (ht.2.trans (h₂.trans hr.1)) hd)

theorem Shape.window_shift (hf : Shape f) (ha : 0 < a) : ShiftOrder (window a f) := by
  intro x y d hxy hd
  have hi (r s) : IntervalIntegrable (fun t => f (t+d)) volume r s :=
    by simpa using (hf.int (r+d) (s+d)).comp_add_right d
  have he (r) : window a f (r+d) = (∫ t in r-a..r+a, f (t+d))/(2*a) := by
    rw [window, intervalIntegral.integral_comp_add_right f, add_sub_right_comm, add_right_comm r d a]
  rw [he y, he x, window, window, div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_total (x+a) (y-a) with h | h
  · exact disjoint_windows hf hd (by linarith) h (by linarith)
  have h₁ : x-a ≤ y-a := by linarith
  have h₂ : x+a ≤ y+a := by linarith
  have h₃ := disjoint_windows hf hd h₁ le_rfl h
  have h₄ := disjoint_windows hf hd h₁ h h₂
  have h₅ := disjoint_windows hf hd h le_rfl h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.int (x-a) (y-a)) (hf.int _ (x+a)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (y-a) (x+a)) (hi _ (y+a)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (x-a) (y-a)) (hi _ (x+a)),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.int (y-a) (x+a)) (hf.int _ (y+a))]
  linarith

theorem Shape.window_cont (hf : Shape f) (a : ℝ) : Continuous (window a f) := by
  have hc : Continuous (mass f) := intervalIntegral.continuous_primitive hf.int 0
  have he : window a f = fun x => (mass f (x+a)-mass f (x-a))/(2*a) :=
    funext fun x => by rw [window, mass_sub hf.int]
  rw [he]
  exact ((hc.comp (continuous_id.add continuous_const)).sub
    (hc.comp (continuous_id.sub continuous_const))).div_const _

theorem Shape.mass_neg (hf : Shape f) (x : ℝ) : mass f (-x) = -mass f x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
  simp only [hf.even, neg_zero] at h
  rw [mass, mass, h, intervalIntegral.integral_symm]

theorem Shape.window_shape (hf : Shape f) (ha : 0 < a) : Shape (window a f) := by
  refine ⟨fun x => div_nonneg (intervalIntegral.integral_nonneg (by linarith)
      (fun u _ => hf.nn u)) (by positivity), ?_, hf.window_shift ha,
    fun _ _ _ => (hf.window_cont a).continuousOn,
    fun _ _ => (hf.window_cont a).intervalIntegrable _ _⟩
  intro x
  have h := intervalIntegral.integral_comp_neg (a := x-a) (b := x+a) f
  simp only [hf.even, neg_add, neg_sub] at h
  rw [window, window, h, show -x+a = a-x by ring, show -x + -a = -x-a by ring]

theorem Shape.window_mass (hf : Shape f) (a x : ℝ) :
    mass (window a f) x = (∫ z in -a..a, mass f (x+z))/(2*a) := by
  have hc : Continuous (mass f) := intervalIntegral.continuous_primitive hf.int 0
  have hi (r s) : IntervalIntegrable (mass f) volume r s := hc.intervalIntegrable _ _
  have he (t : ℝ) : window a f t = (mass f (t+a)-mass f (t-a))/(2*a) := by
    rw [window, mass_sub hf.int]
  have hz : (∫ u in -a..a, mass f u) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) (mass f)
    simp only [hf.mass_neg, intervalIntegral.integral_neg, neg_neg] at h
    linarith
  have ha : IntervalIntegrable (fun v => mass f (v+a)) volume 0 x :=
    (hc.comp (continuous_id.add continuous_const)).intervalIntegrable 0 x
  have hb : IntervalIntegrable (fun v => mass f (v-a)) volume 0 x :=
    (hc.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 x
  rw [mass]
  simp_rw [he]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ha hb, intervalIntegral.integral_comp_add_right (mass f),
    intervalIntegral.integral_comp_sub_right (mass f), zero_add, zero_sub,
    intervalIntegral.integral_comp_add_left (mass f), ← sub_eq_add_neg,
    ← intervalIntegral.integral_interval_sub_left (hi 0 (x+a)) (hi 0 a),
    ← intervalIntegral.integral_interval_sub_left (hi 0 (x-a)) (hi 0 (-a)),
    ← intervalIntegral.integral_interval_sub_left (hi 0 (x+a)) (hi 0 (x-a))]
  rw [← intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _)] at hz
  congr 1
  linarith

end RSFBase.UniformTail

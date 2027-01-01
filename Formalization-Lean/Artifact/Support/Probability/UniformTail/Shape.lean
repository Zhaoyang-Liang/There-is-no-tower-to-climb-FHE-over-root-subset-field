import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # One-dimensional log-concavity and exponential comparison

We encode log-concavity by the four-point inequality for translates,
including at zeros. This convention also covers closed uniform densities.
-/

noncomputable section
namespace RSFBase.UniformTail
open MeasureTheory Set Real

def ShiftOrder (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y d : ℝ⦄, x ≤ y → 0 ≤ d → f x * f (y+d) ≤ f (x+d) * f y

structure Shape (f : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  even : ∀ x, f (-x) = f x
  shift : ShiftOrder f
  reg : ∀ z, 0 ≤ z → 0 < f z → ContinuousOn f (Icc 0 z)
  int : ∀ a b, IntervalIntegrable f volume a b

variable {f g : ℝ → ℝ} {x y z t : ℝ}

theorem Shape.anti (hf : Shape f) (hx : 0 ≤ x) (h : x ≤ y) : f y ≤ f x := by
  have he := hf.shift (show -y ≤ x by linarith) (sub_nonneg.mpr h)
  rw [show -y+(y-x) = -x by ring, add_sub_cancel, hf.even, hf.even] at he
  nlinarith [hf.nn x, hf.nn y]

/-- A strict valley is impossible. At a minimizing point, compare two
equidistant neighbors, one of which is an endpoint. -/
theorem ShiftOrder.no_valley (hh : ShiftOrder g) (hc : ContinuousOn g (Icc x z))
    (hp : ∀ u ∈ Icc x z, 0 < g u) (hxy : x ≤ y) (hyz : y ≤ z) :
    min (g x) (g z) ≤ g y := by
  have hxz := hxy.trans hyz
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxz) hc
  refine le_trans ?_ (hm (show y ∈ Icc x z from ⟨hxy,hyz⟩))
  have hpos := hp u hu
  have hl := hu.1
  have hr := hu.2
  rcases le_total (u-x) (z-u) with ha | ha
  · have h := hh hl (sub_nonneg.mpr hl)
    rw [add_sub_cancel] at h
    have hk : g u ≤ g (u+(u-x)) := hm (show u+(u-x) ∈ Icc x z by constructor <;> linarith)
    exact min_le_of_left_le (le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hk (hp x (left_mem_Icc.mpr hxz)).le).trans h) hpos)
  · have h := hh (show u-(z-u) ≤ u by linarith) (sub_nonneg.mpr hr)
    rw [add_sub_cancel, sub_add_cancel] at h
    have hk : g u ≤ g (u-(z-u)) := hm (show u-(z-u) ∈ Icc x z by constructor <;> linarith)
    exact min_le_of_right_le (le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hk (hp z (right_mem_Icc.mpr hxz)).le).trans h) hpos)

/-- Multiplying the density by an exponential preserves the four-point property. -/
theorem ShiftOrder.tilt (hh : ShiftOrder f) (a : ℝ) :
    ShiftOrder (fun u => f u * exp (a*u)) := by
  intro x y d h hd
  rw [mul_mul_mul_comm, mul_mul_mul_comm (f (x+d)), ← exp_add, ← exp_add,
    show a*x+a*(y+d) = a*(x+d)+a*y by ring]
  exact mul_le_mul_of_nonneg_right (hh h hd) (exp_pos _).le

def model (f : ℝ → ℝ) (t a x : ℝ) := f t * exp (a*(t-x))

theorem model_cont (f : ℝ → ℝ) (t a : ℝ) : Continuous (model f t a) := by
  unfold model; fun_prop

theorem tilt_le_iff (f : ℝ → ℝ) (a x t : ℝ) :
    f x * exp (a*x) ≤ f t * exp (a*t) ↔ f x ≤ model f t a x := by
  rw [model, mul_sub, exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]

theorem le_tilt_iff (f : ℝ → ℝ) (a x t : ℝ) :
    f t * exp (a*t) ≤ f x * exp (a*x) ↔ model f t a x ≤ f x := by
  rw [model, mul_sub, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]

theorem Shape.valley (hf : Shape f) {a : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ y) (h₂ : y ≤ z)
    (hz : 0 < f z) :
    min (f x * exp (a*x)) (f z * exp (a*z)) ≤ f y * exp (a*y) := by
  have hxz := h₁.trans h₂
  have hc := (hf.reg z (h₀.trans hxz) hz).mono (Icc_subset_Icc_left h₀)
  exact (hf.shift.tilt a).no_valley (hc.mul (by fun_prop))
    (fun u hu => mul_pos (hz.trans_le (hf.anti (h₀.trans hu.1) hu.2)) (exp_pos _)) h₁ h₂

/-- Matching the value at t and the integral to its left forces the
exponential to dominate the entire right tail. -/
theorem Shape.model_right (hf : Shape f) (ht : 0 < t) (hp : 0 < f t)
    {a : ℝ} (he : (∫ u in (0:ℝ)..t, f u) = ∫ u in (0:ℝ)..t, model f t a u)
    (hz : t ≤ z) : f z ≤ model f t a z := by
  let H := fun x => f x * exp (a*x)
  rw [← tilt_le_iff]
  by_contra! hn
  have hz' : 0 < f z := pos_of_mul_pos_left
    (lt_trans (mul_pos hp (exp_pos _)) hn) (exp_pos _).le
  have hle (x : ℝ) (hx : x ∈ Icc 0 t) : H x ≤ H t := by
    by_contra! h
    exact (lt_min h hn).not_ge (hf.valley hx.1 hx.2 hz hz')
  have he0 : H 0 = H t := by
    refine (hle 0 (left_mem_Icc.mpr ht.le)).eq_or_lt.resolve_right ?_
    intro h
    have h₁ : f 0 < model f t a 0 := lt_of_not_ge (fun h' => h.not_ge
      ((le_tilt_iff f a 0 t).mpr h'))
    exact he.not_lt (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      ht (hf.reg _ ht.le hp) (model_cont f t a).continuousOn
      (fun x hx => (tilt_le_iff f a x t).mp (hle x ⟨hx.1.le,hx.2⟩))
      ⟨0,left_mem_Icc.mpr ht.le,h₁⟩)
  have hs : ShiftOrder H := hf.shift.tilt a
  have hb (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ n*t → H u ≤ H t := by
    induction n with
    | zero =>
      intro u hu hu'
      simp only [Nat.cast_zero,zero_mul] at hu'
      exact hle u ⟨hu,hu'.trans ht.le⟩
    | succ n ih =>
      intro u hu hu'
      by_cases h : u ≤ t
      · exact hle u ⟨hu,h⟩
      push_cast at hu'
      have hd := hs (show 0 ≤ t from ht.le) (show 0 ≤ u-t by linarith)
      rw [zero_add, add_sub_cancel, he0, mul_comm (H (u-t))] at hd
      exact (le_of_mul_le_mul_left hd (show 0 < H t from mul_pos hp (exp_pos _))).trans
        (ih _ (by linarith) (by linarith))
  obtain ⟨n,hn'⟩ := exists_nat_gt (z/t)
  exact hn.not_ge (hb n z (ht.le.trans hz) ((div_lt_iff₀ ht).mp hn').le)

end RSFBase.UniformTail

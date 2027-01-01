import Artifact.Support.Probability.UniformTail.Shape
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Matching a symmetric density by a truncated exponential -/

noncomputable section
namespace RSFBase.UniformTail
open MeasureTheory Set Real

variable {f g : ℝ → ℝ} {t a b : ℝ}

def mass (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, f u
def second (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, u^2*f u

theorem Shape.mass_mono (hf : Shape f) (ht : 0 ≤ t) (htb : t ≤ b) :
    mass f t ≤ mass f b :=
  intervalIntegral.integral_mono_interval le_rfl ht htb
    (Filter.Eventually.of_forall hf.nn) (hf.int _ _)

theorem Shape.match_rate (hf : Shape f) (ht : 0 < t) (hp : 0 < f t) :
    ∃ a, 0 ≤ a ∧ mass f t = mass (model f t a) t := by
  let F := fun a => mass (model f t a) t
  have h₀ : F 0 ≤ mass f t := by
    apply intervalIntegral.integral_mono_on ht.le ((model_cont _ _ _).intervalIntegrable _ _)
      (hf.int _ _)
    intro u hu
    simpa [model] using hf.anti hu.1 hu.2
  have hc : Continuous F := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := model f t)
    unfold Function.uncurry model
    fun_prop
  let b := 2 * mass f t / (f t * t^2)
  have hn : 0 ≤ mass f t := intervalIntegral.integral_nonneg ht.le fun u _ => hf.nn u
  have hb : 0 ≤ b := by unfold b; positivity
  have h₁ : mass f t ≤ F b := by
    calc
      _ = ∫ u in (0:ℝ)..t, f t * (b*(t-u)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, integral_id]
        unfold b
        field_simp
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on ht.le
        ((by fun_prop : Continuous (fun u : ℝ => f t * (b*(t-u)))).intervalIntegrable _ _)
        ((model_cont _ _ _).intervalIntegrable _ _)
        (fun u _ => mul_le_mul_of_nonneg_left
          (by linarith [add_one_le_exp (b*(t-u))] : b*(t-u) ≤ exp (b*(t-u))) hp.le)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb hc.continuousOn (show mass f t ∈ Icc _ _ from ⟨h₀,h₁⟩)
  exact ⟨a,ha.1,he.symm⟩

/-- To the left of the matching point the density crosses the model
at most once from below. Equal mass gives the moment inequality. -/
theorem Shape.compare_left (hf : Shape f) (ht : 0 < t) (hp : 0 < f t)
    (he : mass f t = mass (model f t a) t) : second (model f t a) t ≤ second f t := by
  let g := model f t a
  let s := {u : ℝ | u ∈ Icc 0 t ∧ g u ≤ f u}
  have ht' : t ∈ s := ⟨right_mem_Icc.mpr ht.le, by simp [g, model]⟩
  have hs : BddBelow s := ⟨0,fun _ h => h.1.1⟩
  let r := sInf s
  have hr : 0 ≤ r := le_csInf ⟨t,ht'⟩ (fun _ h => h.1.1)
  have hle (u : ℝ) (hu : u ∈ Icc 0 t) : (u^2-r^2) * g u ≤ (u^2-r^2) * f u := by
    rcases lt_trichotomy u r with h | h | h
    · apply mul_le_mul_of_nonpos_left _ (by nlinarith [hu.1])
      exact le_of_not_ge (fun h' => h.not_ge (csInf_le hs (show u ∈ s from ⟨hu,h'⟩)))
    · simp [h]
    · obtain ⟨x,hx,hxu⟩ := exists_lt_of_csInf_lt (show s.Nonempty from ⟨t,ht'⟩) h
      have hlo := (le_tilt_iff f a x t).mpr hx.2
      have hv := hf.valley (a := a) hx.1.1 hxu.le hu.2 hp
      exact mul_le_mul_of_nonneg_left ((le_tilt_iff f a u t).mp ((le_min hlo le_rfl).trans hv))
        (by nlinarith)
  have ci : Continuous (fun u : ℝ => u^2-r^2) := by fun_prop
  have hi := intervalIntegral.integral_mono_on ht.le
    (((model_cont f t a).intervalIntegrable _ _).continuousOn_mul ci.continuousOn)
    ((hf.int _ _).continuousOn_mul ci.continuousOn) hle
  have hx (u : ℝ → ℝ) (hu : IntervalIntegrable u volume 0 t) :
      (∫ x in (0:ℝ)..t, (x^2-r^2)*u x) = second u t - r^2*mass u t := by
    simp only [sub_mul, second, mass]
    rw [intervalIntegral.integral_sub (hu.continuousOn_mul (by fun_prop)) (hu.const_mul _),
      intervalIntegral.integral_const_mul]
  rw [hx _ ((model_cont _ _ _).intervalIntegrable _ _), hx _ (hf.int _ _), he] at hi
  linarith only [hi]

theorem Shape.match_cut (hf : Shape f) (ht : 0 < t) (hp : 0 < f t)
    (he : mass f t = mass (model f t a) t) (hb : t ≤ b) :
    ∃ d ∈ Icc t b, mass (model f t a) d = mass f b := by
  have hg (u v : ℝ) : IntervalIntegrable (model f t a) volume u v :=
    (model_cont f t a).intervalIntegrable _ _
  have hc : Continuous (mass (model f t a)) := intervalIntegral.continuous_primitive
    (fun _ _ => hg _ _) 0
  apply intermediate_value_Icc hb hc.continuousOn
  refine ⟨he ▸ hf.mass_mono ht.le hb, ?_⟩
  have ha := intervalIntegral.integral_mono_on hb (hf.int _ _) (hg _ _)
    (fun _ h => hf.model_right ht hp he h.1)
  rw [← intervalIntegral.integral_interval_sub_left (hf.int 0 _) (hf.int 0 _),
    ← intervalIntegral.integral_interval_sub_left (hg 0 _) (hg 0 _)] at ha
  unfold mass at *
  linarith

end RSFBase.UniformTail

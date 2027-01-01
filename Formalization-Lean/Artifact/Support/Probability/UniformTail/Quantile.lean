import Artifact.Support.Probability.UniformTail.Localization
import Artifact.Support.Probability.UniformTail.LogChecks

/-! # Quantile substitution for the truncated exponential -/

noncomputable section
namespace RSFBase.UniformTail
open Real MeasureTheory Set

variable {t a b d p : ℝ} {f : ℝ → ℝ}

def cutExp (a x : ℝ) := 1 - exp (-(a*x))
def densityExp (a x : ℝ) := a * exp (-(a*x))

theorem cutExp_deriv (a x : ℝ) : HasDerivAt (cutExp a) (densityExp a x) x := by
  have h := ((((hasDerivAt_id' x).const_mul a).neg).exp).const_sub 1
  simpa [cutExp, densityExp, mul_comm] using! h

theorem densityExp_mass (a x : ℝ) : mass (densityExp a) x = cutExp a x := by
  have hc : Continuous (densityExp a) := by unfold densityExp; fun_prop
  rw [mass, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := cutExp a)
    (fun u _ => cutExp_deriv a u) (hc.intervalIntegrable _ _)]
  simp [cutExp]

theorem model_normalized {y : ℝ} (ha : 0 < a) (hm : mass (model f t a) d = 1) :
    cutExp a d * model f t a y = densityExp a y := by
  let c := f t * exp (a*t) / a
  have he (x : ℝ) : model f t a x = c * densityExp a x := by
    rw [model, mul_sub, sub_eq_add_neg, exp_add, densityExp]
    unfold c
    field_simp
  have hu : c * cutExp a d = 1 := by
    simp only [mass, he] at hm
    rw [intervalIntegral.integral_const_mul] at hm
    rw [← densityExp_mass]
    exact hm
  rw [he, ← mul_assoc, mul_comm _ c, hu, one_mul]

theorem model_mass {y : ℝ} (ha : 0 < a) (hm : mass (model f t a) d = 1) :
    mass (model f t a) y * cutExp a d = cutExp a y := by
  rw [mul_comm, mass, ← intervalIntegral.integral_const_mul]
  simp_rw [model_normalized ha hm]
  exact densityExp_mass _ _

theorem model_second (ha : 0 < a) (hm : mass (model f t a) d = 1) :
    (∫ u in (0:ℝ)..cutExp a d, log (1-u)^2) =
      a^2 * cutExp a d * second (model f t a) d := by
  have hc : Continuous (densityExp a) := by unfold densityExp; fun_prop
  have hg : ContinuousOn (fun u => log (1-u)^2) (cutExp a '' (uIcc 0 d)) := by
    refine (ContinuousOn.log (by fun_prop : ContinuousOn (fun u : ℝ => 1-u) _) ?_).pow 2
    rintro _ ⟨x,_,rfl⟩
    simp [cutExp, exp_ne_zero]
  have he := intervalIntegral.integral_comp_mul_deriv' (fun u _ => cutExp_deriv a u)
    hc.continuousOn hg
  rw [show cutExp a 0 = 0 by simp [cutExp]] at he
  rw [← he, second, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Function.comp_apply, cutExp, sub_sub_cancel, log_exp]
  rw [← model_normalized (y := x) ha hm]
  unfold cutExp
  ring

private theorem zero_rate (hd : 0 < d) (ht : 0 < t)
    (hm : mass (model f t 0) d = 1) (hs : second (model f t 0) d ≤ 1/3) :
    t ≤ mass (model f t 0) t := by
  simp only [model, zero_mul, exp_zero, mul_one, mass, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hm ⊢
  simp only [second, model, zero_mul, exp_zero, mul_one, intervalIntegral.integral_mul_const,
    integral_pow, Nat.cast_ofNat, zero_pow (by decide : (2:ℕ)+1 ≠ 0), sub_zero] at hs
  have h₁ : d^2 ≤ 1 := by
    have hh : d^3*f t = d^2 := by linear_combination d^2*hm
    linarith
  have h₂ : d ≤ 1 := by nlinarith
  have h₃ : 0 < f t := pos_of_mul_pos_right (by rw [hm]; norm_num : 0 < d*f t) hd.le
  exact le_mul_of_one_le_right ht.le (by nlinarith)

theorem model_comparison (ht : 0 < t) (hd : t ≤ d) (ha : 0 ≤ a)
    (hm : mass (model f t a) d = 1) (hs : second (model f t a) d ≤ 1/3)
    (hc : PrefixNonneg t p) (hp : 0 ≤ p) (hp' : p ≤ 1) (hpt : p ≤ t) :
    p ≤ mass (model f t a) t := by
  rcases ha.eq_or_lt with h | h
  · subst a
    exact hpt.trans (zero_rate (ht.trans_le hd) ht hm hs)
  have hd' := ht.trans_le hd
  have hx : 0 < cutExp a d := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos h hd')))
  have hx' : cutExp a d < 1 := sub_lt_self _ (exp_pos _)
  have he := logSq_bound hc hp hp' hx.le hx'
  rw [model_second h hm] at he
  have hu : log (1-p*cutExp a d)^2 ≤ (a*t)^2 := by
    refine le_of_mul_le_mul_left (he.trans ?_) hx
    have hi := mul_le_mul_of_nonneg_left hs (show 0 ≤ 3*t^2*(a^2*cutExp a d) by positivity)
    linarith
  have hl : -(a*t) ≤ log (1-p*cutExp a d) := by nlinarith [mul_pos h ht]
  rw [← exp_le_exp, exp_log (sub_pos.mpr ((mul_le_of_le_one_left hx.le hp').trans_lt hx'))] at hl
  apply le_of_mul_le_mul_right _ hx
  rw [model_mass h hm, show cutExp a t = 1 - exp (-(a*t)) by rfl]
  linarith

theorem Shape.mass_node (hf : Shape f) (ht : 0 < t) (hb : 0 < b)
    (hm : mass f b = 1) (hs : second f b ≤ 1/3)
    (hc : PrefixNonneg t p) (hp : 0 ≤ p) (hp' : p ≤ 1) (hpt : p ≤ t) : p ≤ mass f t := by
  rcases le_or_gt 1 (mass f t) with h | h
  · exact hp'.trans h
  obtain ⟨a,d,ha,hd,_,hd',he,hu⟩ := hf.localize ht hb hm h
  rw [he]
  exact model_comparison ht hd ha hd' (hu.trans hs) hc hp hp' hpt

end RSFBase.UniformTail

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Error from a differential residual on a thin annulus -/

namespace RSFBase
open Complex Set

private theorem norm_exp_segment_le {L : ℂ} {s x : ℝ} (hs : 1 ≤ s)
    (hr : ‖exp L‖ ≤ s) (hx : x ∈ Icc (0 : ℝ) 1) : ‖exp ((x : ℂ) * L)‖ ≤ s := by
  rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [Complex.norm_exp] at hr
  rcases le_total L.re 0 with hn | hn
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx.1 hn)).trans hs
  · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left hn hx.2)).trans hr

/-- The logarithmic path from 1 to w stays inside the same closed annulus.
The principal logarithm here is only taken at the fixed endpoint. -/
theorem exp_log_segment_annulus {s : ℝ} (hs : 1 ≤ s) {w : ℂ} (hw : w ≠ 0)
    (hr : ‖w‖ ≤ s) (hi : ‖w⁻¹‖ ≤ s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖exp ((x : ℂ) * log w)‖ ≤ s ∧ ‖(exp ((x : ℂ) * log w))⁻¹‖ ≤ s := by
  constructor
  · exact norm_exp_segment_le hs (by rwa [exp_log hw]) hx
  · rw [← exp_neg, ← mul_neg]
    exact norm_exp_segment_le hs (by rwa [exp_neg, exp_log hw]) hx

/-- The principal logarithm has bounded length, including the negative real axis. -/
theorem norm_log_le_of_annulus {s : ℝ} (hs : s ≤ 2) {w : ℂ} (hw : w ≠ 0)
    (hr : ‖w‖ ≤ s) (hi : ‖w⁻¹‖ ≤ s) : ‖log w‖ ≤ 6 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im]
  have hp := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hw)
  have hn := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (inv_ne_zero hw))
  rw [norm_inv, Real.log_inv] at hn
  have ha : |Real.log ‖w‖| ≤ 1 := by
    rw [norm_inv] at hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [abs_arg_le_pi w, Real.pi_lt_four]

/-- Only the deviation of the radius from one contributes to the real
part of the skew Joukowski variable. -/
theorem abs_re_sub_inv_half_le {s : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hr : ‖w‖ ≤ s) (hi : ‖w⁻¹‖ ≤ s) : |((w - w⁻¹) / 2).re| ≤ s - 1 := by
  have hp := norm_pos_iff.mpr hw
  rw [norm_inv] at hi
  have he : (w - w⁻¹).re = w.re / ‖w‖ * (‖w‖ - ‖w‖⁻¹) := by
    rw [sub_re, inv_re, normSq_eq_norm_sq]
    field_simp
  have hs : 2 ≤ ‖w‖ + ‖w‖⁻¹ := by
    field_simp
    nlinarith [sq_nonneg (‖w‖ - 1)]
  have hu : |w.re / ‖w‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact abs_re_le_norm w
  rw [div_ofNat_re, he, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans ?_
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Both the exponential and its integrating factor are bounded by two. -/
theorem norm_exp_sub_inv_half_le {s ω : ℝ} (hω : 0 ≤ ω) (hsmall : ω * (s - 1) ≤ 1 / 2)
    {w : ℂ} (hw : w ≠ 0) (hr : ‖w‖ ≤ s) (hi : ‖w⁻¹‖ ≤ s) :
    ‖exp ((ω : ℂ) * ((w - w⁻¹) / 2))‖ ≤ 2 ∧
      ‖exp (-((ω : ℂ) * ((w - w⁻¹) / 2)))‖ ≤ 2 := by
  have he : |((ω : ℂ) * ((w - w⁻¹) / 2)).re| ≤ 1 / 2 := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg hω]
    exact (mul_le_mul_of_nonneg_left (abs_re_sub_inv_half_le hw hr hi) hω).trans hsmall
  have h2 : Real.exp (1 / 2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [norm_exp, norm_exp, neg_re]
  exact ⟨(Real.exp_le_exp.mpr (abs_le.mp he).2).trans h2,
    (Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp he).1)).trans h2⟩

/-- Along the exponential path the integrating factor converts the
differential residual into a derivative with respect to a real parameter. -/
theorem hasDerivAt_annulus_integrating_factor (Q D : ℂ → ℂ)
    (hd : ∀ w : ℂ, w ≠ 0 → HasDerivAt Q (D w) w) (ω : ℝ) (L : ℂ) (x : ℝ) :
    let z := fun t : ℝ => exp ((t : ℂ) * L)
    let f := fun t : ℝ => Q (z t) * exp (-((ω : ℂ) * ((z t - (z t)⁻¹) / 2)))
    HasDerivAt f
      (L * (z x * D (z x) - (ω : ℂ) * ((z x + (z x)⁻¹) / 2) * Q (z x)) *
        exp (-((ω : ℂ) * ((z x - (z x)⁻¹) / 2)))) x := by
  intro z f
  have hn : z x ≠ 0 := exp_ne_zero _
  have hz : HasDerivAt z (z x * L) x := by
    have he : HasDerivAt (fun t : ℂ => exp (t * L)) (exp ((x : ℂ) * L) * L) (x : ℂ) := by
      simpa using ((hasDerivAt_id' (x : ℂ)).mul_const L).cexp
    exact he.comp_ofReal
  have hi : HasDerivAt (fun t => (z t)⁻¹) (-(z x)⁻¹ * L) x := by
    convert! hz.inv hn using 1
    field_simp
  have hu : HasDerivAt (fun t => (z t - (z t)⁻¹) / 2) (((z x + (z x)⁻¹) / 2) * L) x := by
    convert! (hz.sub hi).div_const (2 : ℂ) using 1
    ring
  have he := ((hu.const_mul (ω : ℂ)).neg).cexp
  convert! ((hd (z x) hn).comp x hz).mul he using 1
  simp only [Function.comp_apply, Pi.neg_apply]
  ring

/-- Propagate separate residual and initial errors along the annulus.
The real segment mean-value inequality costs six for the logarithmic path
and two for each of the integrating factor and its inverse. -/
theorem annulus_ode_error_bound (Q D : ℂ → ℂ)
    (hd : ∀ w : ℂ, w ≠ 0 → HasDerivAt Q (D w) w)
    {s ω δ δ₀ : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) (hω : 0 ≤ ω)
    (hsmall : ω * (s - 1) ≤ 1 / 2)
    (hres : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ s → ‖z⁻¹‖ ≤ s →
      ‖z * D z - (ω : ℂ) * ((z + z⁻¹) / 2) * Q z‖ ≤ δ)
    (hinit : ‖Q 1 - 1‖ ≤ δ₀) {w : ℂ} (hw : w ≠ 0) (hr : ‖w‖ ≤ s) (hi : ‖w⁻¹‖ ≤ s) :
    ‖Q w - exp ((ω : ℂ) * ((w - w⁻¹) / 2))‖ ≤ (12 * δ + δ₀) * 2 := by
  let L := log w
  let z := fun x : ℝ => exp ((x : ℂ) * L)
  let p := fun u : ℂ => (ω : ℂ) * ((u - u⁻¹) / 2)
  let f := fun x : ℝ => Q (z x) * exp (-(p (z x)))
  let g := fun x : ℝ => L * (z x * D (z x) - (ω : ℂ) * ((z x + (z x)⁻¹) / 2) * Q (z x)) *
    exp (-(p (z x)))
  have hf (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt f (g x) (Icc (0 : ℝ) 1) x :=
    (hasDerivAt_annulus_integrating_factor Q D hd ω L x).hasDerivWithinAt
  have hL : ‖L‖ ≤ 6 := norm_log_le_of_annulus hs' hw hr hi
  have hg (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : ‖g x‖ ≤ 12 * δ := by
    obtain ⟨hxr, hxi⟩ := exp_log_segment_annulus hs hw hr hi (Ico_subset_Icc_self hx)
    have hxn : z x ≠ 0 := exp_ne_zero _
    have h₁ := hres (z x) hxn hxr hxi
    have h₂ := (norm_exp_sub_inv_half_le hω hsmall hxn hxr hxi).2
    unfold g
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul hL h₁ (norm_nonneg _) (by norm_num)) h₂
      (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans h₁))).trans ?_
    exact le_of_eq (by ring)
  have hdiff : ‖Q w * exp (-(p w)) - Q 1‖ ≤ 12 * δ := by
    simpa [f, p, z, L, exp_log hw] using norm_image_sub_le_of_norm_deriv_le_segment_01' hf hg
  have hfinal : ‖Q w * exp (-(p w)) - 1‖ ≤ 12 * δ + δ₀ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Q 1) _).trans (add_le_add hdiff hinit)
  have he : Q w - exp (p w) = (Q w * exp (-(p w)) - 1) * exp (p w) := by
    rw [sub_mul, one_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  change ‖Q w - exp (p w)‖ ≤ _
  rw [he, norm_mul]
  exact mul_le_mul hfinal (norm_exp_sub_inv_half_le hω hsmall hw hr hi).1
    (norm_nonneg _) ((norm_nonneg _).trans hfinal)

/-- With a common tolerance the uniform error is at most 26 times the tolerance. -/
theorem annulus_ode_error (Q D : ℂ → ℂ)
    (hd : ∀ w : ℂ, w ≠ 0 → HasDerivAt Q (D w) w)
    {s ω δ : ℝ} (hs : 1 < s) (hs' : s ≤ 1 + 32 / 2 ^ 24) (hω : 0 ≤ ω) (hω' : ω ≤ 84)
    (hres : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ s → ‖z⁻¹‖ ≤ s →
      ‖z * D z - (ω : ℂ) * ((z + z⁻¹) / 2) * Q z‖ ≤ δ)
    (hinit : ‖Q 1 - 1‖ ≤ δ) {w : ℂ} (hw : w ≠ 0) (hr : ‖w‖ ≤ s) (hi : ‖w⁻¹‖ ≤ s) :
    ‖Q w - exp ((ω : ℂ) * ((w - w⁻¹) / 2))‖ ≤ 26 * δ := by
  have hsmall : ω * (s - 1) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right hω' (sub_nonneg.mpr hs.le)).trans ?_
    linarith
  exact (annulus_ode_error_bound Q D hd hs.le (by linarith) hω hsmall hres hinit hw hr hi).trans
    (le_of_eq (by ring))

end RSFBase

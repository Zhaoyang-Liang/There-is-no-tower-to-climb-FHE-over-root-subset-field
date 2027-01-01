import Artifact.Support.Analysis.LaurentVector
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Coefficient formula for the differential residual of a finite Laurent sum -/

namespace RSFBase.LaurentVector

/-- Multiply successive coefficients by n, n+1, n+2, …, keeping the same
list length and the same starting exponent. -/
def weightExponents (n : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: c => n * a :: weightExponents (n + 1) c

/-- Integral residual at frequency num/den, represented from exponent −d−1.
The two copies of c contribute the shifts by −1 and +1 respectively. -/
def residual (d : ℕ) (num den : ℤ) (c : List ℤ) : List ℤ :=
  add (smul (2 * den) (0 :: weightExponents (-(d : ℤ)) c))
    (smul (-num) (add c (0 :: 0 :: c)))

private theorem hasDerivAt_horner_weight (n : ℤ) (c : List ℤ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun z => horner z c)
      ((horner w (weightExponents n c) - (n : ℂ) * horner w c) / w) w := by
  induction c generalizing n with
  | nil =>
    simpa only [weightExponents, horner, mul_zero, sub_zero, zero_div] using
      hasDerivAt_const w (0 : ℂ)
  | cons a c ih =>
    have h := ((hasDerivAt_id' w).mul (ih (n + 1))).const_add (a : ℂ)
    refine h.congr_deriv ?_
    rw [weightExponents, horner, horner, Int.cast_mul, Int.cast_add, Int.cast_one]
    field_simp
    ring

/-- Differentiation off zero is evaluated by weighting each Laurent
coefficient and dividing the result by w. -/
theorem hasDerivAt_eval_weight (d : ℕ) (c : List ℤ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (eval d c) (eval d (weightExponents (-(d : ℤ)) c) w / w) w := by
  have hp := hasDerivAt_zpow (-(d : ℤ)) w (Or.inl hw)
  simp only [zpow_sub₀ hw, zpow_one, zpow_neg, zpow_natCast, ← inv_pow] at hp
  refine (hp.mul (hasDerivAt_horner_weight (-(d : ℤ)) c hw)).congr_deriv ?_
  rw [eval]
  ring

/-- The residual list evaluates to the signed sum of an exponent-weighted
polynomial and its two shifts. No division by the frequency denominator
is needed for this identity. -/
theorem eval_residual (d : ℕ) (num den : ℤ) (c : List ℤ) {w : ℂ} (hw : w ≠ 0) :
    eval (d + 1) (residual d num den c) w =
      2 * (den : ℂ) * eval d (weightExponents (-(d : ℤ)) c) w -
        (num : ℂ) * (w + w⁻¹) * eval d c w := by
  have hl : eval (d + 1) c w = w⁻¹ * eval d c w := by
    rw [eval, eval, pow_succ, mul_assoc, mul_left_comm]
  have hr : eval d (0 :: c) w = w * eval d c w := by
    rw [eval, eval, horner, Int.cast_zero, zero_add, mul_left_comm]
  rw [residual, eval_add, eval_smul, eval_smul, eval_cons_zero _ _ hw, eval_add,
    eval_cons_zero _ _ hw, hl, hr, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
  ring

/-- The integer residual is exactly twice the frequency denominator times
the difference between w times the derivative and the prescribed multiple
of the Laurent sum. -/
theorem residual_correct (d : ℕ) (num den : ℤ) (c : List ℤ) (hden : 0 < den) :
    ∃ D : ℂ → ℂ, (∀ w : ℂ, w ≠ 0 → HasDerivAt (eval d c) (D w) w) ∧
      ∀ w : ℂ, w ≠ 0 →
        w * D w - (((num : ℝ) / den : ℝ) : ℂ) * ((w + w⁻¹) / 2) * eval d c w =
          eval (d + 1) (residual d num den c) w / (2 * (den : ℂ)) := by
  refine ⟨fun w => eval d (weightExponents (-(d : ℤ)) c) w / w,
    fun _ hw => hasDerivAt_eval_weight d c hw, ?_⟩
  intro w hw
  have hd : (den : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hden.ne'
  rw [eval_residual d num den c hw, mul_div_cancel₀ _ hw,
    Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_intCast]
  field_simp

/-- Scaling all coefficients by one common denominator scales the
derivative and its residual by the same factor. -/
theorem residual_correct_scaled (d : ℕ) (num den : ℤ) (c : List ℤ) (hden : 0 < den) (B : ℂ) :
    ∃ D : ℂ → ℂ, (∀ w : ℂ, w ≠ 0 → HasDerivAt (fun z => eval d c z / B) (D w) w) ∧
      ∀ w : ℂ, w ≠ 0 →
        w * D w - (((num : ℝ) / den : ℝ) : ℂ) * ((w + w⁻¹) / 2) * (eval d c w / B) =
          eval (d + 1) (residual d num den c) w / (2 * (den : ℂ) * B) := by
  obtain ⟨D, hD, he⟩ := residual_correct d num den c hden
  refine ⟨fun w => D w / B, fun w hw => (hD w hw).div_const B, ?_⟩
  intro w hw
  rw [← mul_div_assoc, ← mul_div_assoc, div_sub_div_same, he w hw, div_div]

end RSFBase.LaurentVector

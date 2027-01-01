import Artifact.Support.Analysis.LaurentMass
import Artifact.Support.Analysis.LaurentResidual
import Artifact.Support.Analysis.AnnulusODE

/-! # Integer certificates for approximation on a thin annulus -/

namespace RSFBase.LaurentVector

theorem length_add (a b : List ℤ) : (add a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [add]
  | cons x a ih =>
    cases b with
    | nil => simp [add]
    | cons y b => simp [add, ih, max_add_add_right]

theorem length_weightExponents (n : ℤ) (c : List ℤ) :
    (weightExponents n c).length = c.length := by
  induction c generalizing n with
  | nil => rfl
  | cons x c ih => simp [weightExponents, ih]

theorem length_residual (d : ℕ) (num den : ℤ) (c : List ℤ) :
    (residual d num den c).length = c.length + 2 := by
  simp only [residual, length_add, smul, List.length_map, List.length_cons, length_weightExponents]
  omega

theorem eval_one (d : ℕ) (c : List ℤ) : eval d c 1 = (c.sum : ℂ) := by
  rw [eval, inv_one, one_pow, one_mul]
  induction c with
  | nil => simp [horner]
  | cons x c ih => simp [horner, ih]

variable {d : ℕ} {num den B P : ℤ} {c : List ℤ} {w : ℂ}

/-- The exact initial-value test uses only the integer sum of the coefficients. -/
theorem norm_eval_one_sub_one_le (d : ℕ) (hB : 0 < B) (hP : 0 < P)
    (hinit : |c.sum - B| * P ≤ B) :
    ‖eval d c 1 / (B : ℂ) - 1‖ ≤ 1 / (P : ℝ) := by
  have hb : 0 < (B : ℝ) := Int.cast_pos.mpr hB
  rw [eval_one, div_sub_one (Int.cast_ne_zero.mpr hB.ne'), ← Int.cast_sub, norm_div,
    Complex.norm_intCast, Complex.norm_intCast, abs_of_pos hb, ← Int.cast_abs,
    div_le_div_iff₀ hb (Int.cast_pos.mpr hP), one_mul]
  exact_mod_cast hinit

/-- The annulus mass bound cancels the factor two in the integral residual. -/
theorem norm_eval_residual_div_le (hd : d ≤ 511) (hl : c.length ≤ d + 512)
    (hden : 0 < den) (hB : 0 < B) (hP : 0 < P)
    (hmass : (mass (residual d num den c) : ℤ) * P ≤ den * B)
    (hr : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24) :
    ‖eval (d + 1) (residual d num den c) w / (2 * (den : ℂ) * (B : ℂ))‖ ≤
      1 / (P : ℝ) := by
  have hlen : (residual d num den c).length ≤ d + 1 + 513 := by
    rw [length_residual]
    omega
  have he := norm_eval_le_mass (show d + 1 ≤ 512 by omega) hlen hr hi
  have hb : 0 < (B : ℝ) := Int.cast_pos.mpr hB
  have hn : 0 < (den : ℝ) := Int.cast_pos.mpr hden
  have hp : 0 < (P : ℝ) := Int.cast_pos.mpr hP
  have hm : (mass (residual d num den c) : ℝ) * P ≤ (den : ℝ) * B := by
    exact_mod_cast hmass
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_intCast, Complex.norm_intCast,
    abs_of_pos hn, abs_of_pos hb, div_le_div_iff₀ (by positivity) hp, one_mul,
    mul_assoc 2 (den : ℝ)]
  refine (mul_le_mul_of_nonneg_right he hp.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

/-- Uniform exponential approximation from integer comparisons at the
initial point and on the differential residual. -/
theorem norm_eval_sub_exp_le_of_certificate (hd : d ≤ 511) (hl : c.length ≤ d + 512)
    (hden : 0 < den) (hB : 0 < B) (hP : 0 < P)
    (hω : 0 ≤ (num : ℝ) / den) (hω' : (num : ℝ) / den ≤ 84)
    (hmass : (mass (residual d num den c) : ℤ) * P ≤ den * B)
    (hinit : |c.sum - B| * P ≤ B)
    (hw : w ≠ 0) (hr : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24) :
    ‖eval d c w / (B : ℂ) - Complex.exp ((((num : ℝ) / den : ℝ) : ℂ) * ((w - w⁻¹) / 2))‖ ≤
      26 * (1 / (P : ℝ)) := by
  obtain ⟨D, hD, hres⟩ := residual_correct_scaled d num den c hden B
  refine annulus_ode_error _ D hD (by norm_num) le_rfl hω hω' ?_
    (norm_eval_one_sub_one_le d hB hP hinit) hw hr hi
  intro z hz hz₁ hz₂
  rw [hres z hz]
  exact norm_eval_residual_div_le hd hl hden hB hP hmass hz₁ hz₂

end RSFBase.LaurentVector

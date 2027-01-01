import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.Round

/-! # Finite equally spaced projections in the plane -/

namespace RSFBase
open Real

variable {M : ℕ}

noncomputable def angleOf (j : Fin M) : ℝ := 2 * π * (j.val:ℝ) / M

theorem angular_coverage (hM : 0 < M) (θ : ℝ) :
    ∃ j : Fin M, cos (π / M) ≤ cos (θ - angleOf j) := by
  let h := 2 * π / M
  have hp : 0 < h := by unfold h; positivity
  let k := round (θ/h)
  let q := k / (M:ℤ)
  have hm : (0:ℤ) < M := by exact_mod_cast hM
  have hlo := Int.emod_nonneg k hm.ne'
  have hhi := Int.emod_lt_of_pos k hm
  let j : Fin M := ⟨(k % (M:ℤ)).toNat, by omega⟩
  have hj : (j.val : ℤ) + (M : ℤ) * q = k := by
    rw [show (j.val:ℤ) = k % (M:ℤ) from Int.toNat_of_nonneg hlo]
    exact Int.emod_add_mul_ediv _ _
  have hj' : (j.val : ℝ) + (M : ℝ) * q = k := by exact_mod_cast hj
  have he : θ - angleOf j = (θ - h * k) + q * (2*π) := by
    unfold angleOf h
    rw [← hj']
    field_simp
    ring
  have hnear : |θ - h * k| ≤ π / M := by
    rw [show θ - h * k = h * (θ/h - k) by rw [mul_sub, mul_div_cancel₀ _ hp.ne'],
      abs_mul, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left (abs_sub_round _) hp.le).trans_eq ?_
    unfold h
    ring
  refine ⟨j, ?_⟩
  rw [he, cos_add_int_mul_two_pi, ← cos_abs (θ - h * k)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (div_le_self pi_pos.le
    (by exact_mod_cast hM)) hnear

theorem cos_mesh_pos (hM : 3 ≤ M) : 0 < cos (π / M) := by
  have h : (2:ℝ) < M := by exact_mod_cast hM
  exact cos_pos_of_mem_Ioo ⟨by linarith [show 0 < π / M by positivity, pi_pos],
    div_lt_div_of_pos_left pi_pos (by norm_num) h⟩

theorem project_direction (hM : 0 < M) (z : ℂ) :
    ∃ j : Fin M, ‖z‖ * cos (π / M) ≤ cos (angleOf j) * z.re + sin (angleOf j) * z.im := by
  obtain ⟨j, hj⟩ := angular_coverage hM z.arg
  refine ⟨j, (mul_le_mul_of_nonneg_left hj (norm_nonneg z)).trans_eq ?_⟩
  rw [Real.cos_sub, mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg]
  ring

end RSFBase

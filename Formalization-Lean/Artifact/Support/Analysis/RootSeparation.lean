import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Separation of roots via a finite geometric sum -/

namespace RSFBase
open Finset

/-- A geometric sum in the closed unit disk deviates from its value at one
by at most the derivative at one times the displacement. -/
theorem geom_sum_distance {z : ℂ} (hz : ‖z‖ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) - ‖∑ i ∈ range m, z ^ i‖ ≤
      (m * (m - 1 : ℝ) / 2) * ‖z - 1‖ := by
  have hpow (i : ℕ) : ‖1 - z ^ i‖ ≤ (i : ℝ) * ‖z - 1‖ := by
    rw [norm_sub_rev, ← geom_sum_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum (s := range i) (f := fun j => ‖z ^ j‖)
      (g := fun _ => (1 : ℝ)) fun j _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz)
  have hs : (∑ i ∈ range m, (i : ℝ)) = m * (m - 1 : ℝ) / 2 := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two m)
    rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hm,
      Nat.cast_one] at e
    linarith
  calc
    _ ≤ ‖(m : ℂ) - ∑ i ∈ range m, z ^ i‖ := by
      simpa using norm_sub_norm_le (m : ℂ) (∑ i ∈ range m, z ^ i)
    _ = ‖∑ i ∈ range m, (1 - z ^ i)‖ := by simp [sum_sub_distrib]
    _ ≤ ∑ i ∈ range m, ‖1 - z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range m, i * ‖z - 1‖ := sum_le_sum fun i _ => hpow i
    _ = _ := by rw [← sum_mul, hs]

/-- Distinct preimages under the map x ↦ x^m - x are separated whenever
at least one has modulus at least one. -/
theorem power_sub_separation_of_norm_le {m : ℕ} (hm : 2 ≤ m) {z w : ℂ}
    (hz : 1 ≤ ‖z‖) (hw : ‖w‖ ≤ ‖z‖)
    (he : w ^ m - w = z ^ m - z) (hne : w ≠ z) :
    2 / (m : ℝ) ≤ ‖w - z‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
  have hneq : w / z - 1 ≠ 0 := sub_ne_zero.mpr (fun e => hne ((div_eq_one_iff_eq hz0).mp e))
  have hs : ∑ i ∈ range m, (w / z) ^ i = z / z ^ m := by
    apply mul_right_cancel₀ hneq
    rw [geom_sum_mul, div_pow]
    field_simp
    linear_combination he
  have h1 : ‖w / z‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ hw (norm_nonneg _)
  have hn := geom_sum_distance h1 (m := m) (by omega)
  have h2 : ‖z / z ^ m‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ (le_self_pow₀ hz (by omega)) (by positivity)
  have h3 : ‖w / z - 1‖ ≤ ‖w - z‖ := by
    rw [← div_self hz0, ← sub_div, norm_div]
    exact div_le_self (norm_nonneg _) hz
  rw [hs] at hn
  have hmp : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m from hm)
  have hm' : 0 < (m : ℝ) - 1 := by linarith
  have h4 := hn.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hm'
  linarith

end RSFBase

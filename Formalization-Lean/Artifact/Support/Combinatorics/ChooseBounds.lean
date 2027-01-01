import Mathlib.Data.Nat.Choose.Bounds

/-! # A lower estimate for the number of subsets -/

namespace RSFBase

/-- The usual lower bound for a binomial coefficient, with denominators cleared.
The empty subset is included. -/
theorem pow_le_pow_mul_choose {k m : ℕ} (h : k ≤ m) : m ^ k ≤ k ^ k * m.choose k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ m =>
      have hkm := Nat.le_of_succ_le_succ h
      have hk : 0 < k ^ k := by
        cases k with
        | zero => simp
        | succ k => exact Nat.pow_pos (Nat.succ_pos k)
      have hratio : k * (m + 1) ≤ (k + 1) * m := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        exact Nat.add_le_add_left hkm _
      refine Nat.le_of_mul_le_mul_left ?_ hk
      calc
        k ^ k * (m + 1) ^ (k + 1) = (k * (m + 1)) ^ k * (m + 1) := by
          rw [mul_pow, pow_succ, mul_assoc]
        _ ≤ ((k + 1) * m) ^ k * (m + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hratio _)
        _ = (k + 1) ^ k * m ^ k * (m + 1) := by rw [mul_pow]
        _ ≤ (k + 1) ^ k * (k ^ k * m.choose k) * (m + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ih hkm))
        _ = k ^ k * (k + 1) ^ k * ((m + 1) * m.choose k) := by ac_rfl
        _ = k ^ k * ((k + 1) ^ (k + 1) * (m + 1).choose (k + 1)) := by
          rw [Nat.add_one_mul_choose_eq, pow_succ]
          ac_rfl

end RSFBase

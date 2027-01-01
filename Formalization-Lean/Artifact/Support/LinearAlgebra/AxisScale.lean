import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Normalization of the mixed minors in an axis product -/

noncomputable section
namespace RSFBase

/-- The accumulated factor on a mixed minor with a selected and b unprocessed rows. -/
def axisScale (a b : ℕ) : ℂ :=
  (Real.sqrt ((a.factorial : ℝ) * b.factorial / (a + b).factorial) : ℂ)

@[simp] theorem axisScale_zero_left (b : ℕ) : axisScale 0 b = 1 := by
  have hb : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos b).ne'
  simp [axisScale, div_self hb]

@[simp] theorem axisScale_zero_right (a : ℕ) : axisScale a 0 = 1 := by
  have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  simp [axisScale, div_self ha]

/-- The a + 1 equal row expansions and the layer normalization update this factor. -/
theorem axisScale_succ (a b : ℕ) :
    ((a + 1) : ℂ) * axisScale a (b + 1) / Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ)) =
      axisScale (a + 1) b := by
  have ha : 0 < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  have hb : 0 < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  have hk : 0 < ((a + 1 + b).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (a + 1 + b)
  unfold axisScale
  rw [show a + (b + 1) = a + 1 + b by omega, Nat.factorial_succ a, Nat.factorial_succ b]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_inj]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

end RSFBase

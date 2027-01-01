import Mathlib.Data.Real.Basic

/-! # Distance weights in a squared interpolation row -/

namespace RSFBase

/-- The index a is zero-based. The numerator accounts for a pairs with
earlier entries, and the denominator comes from the distinguished root. -/
noncomputable def radialWeight (k a : ℕ) (d : ℝ) : ℝ :=
  d ^ (4 * a) / d ^ (2 * (k - 2))

theorem radialWeight_nonneg (k a : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ radialWeight k a d := div_nonneg (pow_nonneg hd _) (pow_nonneg hd _)

theorem radialWeight_pos (k a : ℕ) {d : ℝ} (hd : 0 < d) :
    0 < radialWeight k a d := div_pos (pow_pos hd _) (pow_pos hd _)

end RSFBase

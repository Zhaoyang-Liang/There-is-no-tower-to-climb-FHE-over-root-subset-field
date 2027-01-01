import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith

/-! # Nearest-integer rounding with ties to even -/

noncomputable section
namespace RSFBase

/-- Use the even endpoint of every half-integer interval. Elsewhere the
nearest integer is unique and agrees with mathlib's round. -/
def roundTiesToEven (x : ℝ) : ℤ :=
  if Int.fract x = 1 / 2 then
    if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1
  else round x

/-- The parity rule applies to positive and negative half-integers alike. -/
theorem roundTiesToEven_half (n : ℤ) :
    roundTiesToEven ((n : ℝ) + 1 / 2) = if Even n then n else n + 1 := by
  have hf : ⌊(n : ℝ) + 1 / 2⌋ = n := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have ht : Int.fract ((n : ℝ) + 1 / 2) = 1 / 2 := by
    rw [Int.fract, hf]
    ring
  simp only [roundTiesToEven, ht, hf, ↓reduceIte]

theorem even_roundTiesToEven_half (n : ℤ) :
    Even (roundTiesToEven ((n : ℝ) + 1 / 2)) := by
  rw [roundTiesToEven_half]
  split
  · assumption
  · next h => exact even_add_one.mpr ((Int.even_or_odd n).resolve_left h)

/-- Changing which endpoint is chosen at a tie preserves the distance. -/
theorem abs_sub_roundTiesToEven_eq (x : ℝ) :
    |x - roundTiesToEven x| = |x - round x| := by
  unfold roundTiesToEven
  split
  · next h =>
    rw [abs_sub_round_eq_min, h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, min_self]
    rw [Int.fract] at h
    split
    · rw [h, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · rw [Int.cast_add, Int.cast_one, show x - (⌊x⌋ + 1 : ℝ) = -(1 / 2) by linarith,
        abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · rfl

/-- No integer lies closer than the selected one. -/
theorem roundTiesToEven_nearest (x : ℝ) (n : ℤ) :
    |x - roundTiesToEven x| ≤ |x - n| := by
  rw [abs_sub_roundTiesToEven_eq]
  exact round_le x n

theorem abs_sub_roundTiesToEven (x : ℝ) : |x - roundTiesToEven x| ≤ 1 / 2 := by
  rw [abs_sub_roundTiesToEven_eq]
  exact abs_sub_round x

/-- Transfer any scalar half-unit guarantee to a real complex coordinate
after multiplication by a real scale. -/
theorem norm_sub_scaled_real_le_half (r : ℝ → ℤ) (hr : ∀ x, |x - r x| ≤ 1 / 2)
    (Δ : ℝ) {z : ℂ} (hz : z.im = 0) :
    ‖(r (Δ * z.re) : ℂ) - (Δ : ℂ) * z‖ ≤ 1 / 2 := by
  have he : (z.re : ℂ) = z := Complex.ext rfl hz.symm
  rw [norm_sub_rev, ← Complex.ofReal_intCast,
    show (Δ : ℂ) * z = ((Δ * z.re : ℝ) : ℂ) by rw [Complex.ofReal_mul, he],
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hr _

end RSFBase

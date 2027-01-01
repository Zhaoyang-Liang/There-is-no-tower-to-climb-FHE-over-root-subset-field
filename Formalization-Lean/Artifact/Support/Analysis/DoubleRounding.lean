import Artifact.Support.Analysis.RoundingStability
import Mathlib.Tactic.FieldSimp

/-! # Exact double rounding with odd denominators -/

namespace RSFBase

variable {p P : ℕ}

/-- An integral numerator divided by an odd number is at least 1/(2p)
from every half-integer. -/
theorem halfIntegerDist_div_odd (hp : Odd p) (z : ℤ) :
    1 / (2 * (p : ℝ)) ≤ halfIntegerDist ((z : ℝ) / p) := by
  rw [halfIntegerDist_div_natCast z hp.pos]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (1 : ℤ) ≤ |2 * (z % (p : ℤ)) - p| := by
    by_contra hneg
    have hz := Int.abs_lt_one_iff.mp (lt_of_not_ge hneg)
    obtain ⟨k, hk⟩ := hp
    omega
  exact_mod_cast h

/-- In particular there are no ties, including when the numerator is negative. -/
theorem roundTiesToEven_div_odd_lt (hp : Odd p) (z : ℤ) :
    |(z : ℝ) / p - roundTiesToEven ((z : ℝ) / p)| < 1 / 2 := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hg := lt_of_lt_of_le (by positivity : 0 < 1 / (2 * (p : ℝ))) (halfIntegerDist_div_odd hp z)
  linarith [abs_sub_roundTiesToEven_add_halfIntegerDist ((z : ℝ) / p)]

/-- The tie-to-even convention is translation invariant on odd-denominator inputs. -/
theorem roundTiesToEven_div_odd_shift (hp : Odd p) (z k : ℤ) :
    roundTiesToEven (((z + (p : ℤ) * k : ℤ) : ℝ) / p) =
      roundTiesToEven ((z : ℝ) / p) + k := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  apply roundTiesToEven_eq_of_lt_half
  rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div,
    mul_div_cancel_left₀ _ hp', add_sub_add_right_eq_sub]
  exact roundTiesToEven_div_odd_lt hp z

/-- Rounding A/P first and dividing the sum by p gives exactly the same
integer as one rounding of (Pz+A)/(Pp). Both divisors must be odd here. -/
theorem roundTiesToEven_double (hP : Odd P) (hp : Odd p) (z A : ℤ) :
    roundTiesToEven (((z + roundTiesToEven ((A : ℝ) / P) : ℤ) : ℝ) / p) =
      roundTiesToEven ((((P : ℤ) * z + A : ℤ) : ℝ) / ((P * p : ℕ) : ℝ)) := by
  have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.pos.ne'
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let m := z + roundTiesToEven ((A : ℝ) / P)
  let x := (m : ℝ) / p
  let y := (((P : ℤ) * z + A : ℤ) : ℝ) / ((P * p : ℕ) : ℝ)
  have he : y - x = ((A : ℝ) / P - roundTiesToEven ((A : ℝ) / P)) / p := by
    unfold y x m
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_add, Nat.cast_mul]
    field_simp
    ring
  have hxy : |y - x| < halfIntegerDist x := by
    refine lt_of_lt_of_le ?_ (halfIntegerDist_div_odd hp m)
    rw [he, abs_div, abs_of_pos hp', ← div_div]
    exact div_lt_div_of_pos_right (roundTiesToEven_div_odd_lt hP A) hp'
  symm
  apply roundTiesToEven_eq_of_lt_half
  exact (abs_sub_le y x _).trans_lt (by
    have H := abs_sub_roundTiesToEven_add_halfIntegerDist x
    change |y - x| + |x - roundTiesToEven x| < 1 / 2
    linarith)

end RSFBase

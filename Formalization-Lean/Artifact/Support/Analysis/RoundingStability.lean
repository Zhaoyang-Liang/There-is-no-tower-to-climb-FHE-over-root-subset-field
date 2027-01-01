import Artifact.Support.Analysis.RoundTiesToEven
import Mathlib.Data.Int.ModEq

/-! # Distance to half-integers and stability of nearest-integer rounding -/

noncomputable section
namespace RSFBase

/-- The distance to the nearest half-integer. -/
def halfIntegerDist (x : ℝ) : ℝ := |Int.fract x - 1 / 2|

theorem halfIntegerDist_eq (x : ℝ) :
    halfIntegerDist x = |x - ((⌊x⌋ : ℝ) + 1 / 2)| := by
  rw [halfIntegerDist, Int.fract, sub_add_eq_sub_sub]

theorem halfIntegerDist_le (x : ℝ) (k : ℤ) :
    halfIntegerDist x ≤ |x - ((k : ℝ) + 1 / 2)| := by
  rw [halfIntegerDist_eq]
  rcases lt_trichotomy k ⌊x⌋ with h | rfl | h
  · have hk : (k : ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast (show k + 1 ≤ ⌊x⌋ by omega)
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x,
      le_abs_self (x - ((k : ℝ) + 1 / 2))]
  · exact le_rfl
  · have hk : (⌊x⌋ : ℝ) + 1 ≤ k := by exact_mod_cast (show ⌊x⌋ + 1 ≤ k by omega)
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x,
      neg_le_abs (x - ((k : ℝ) + 1 / 2))]

/-- The distance to the selected nearest integer and the half-integer gap sum to 1/2. -/
theorem abs_sub_roundTiesToEven_add_halfIntegerDist (x : ℝ) :
    |x - roundTiesToEven x| + halfIntegerDist x = 1 / 2 := by
  rw [abs_sub_roundTiesToEven_eq, abs_sub_round_eq_min, halfIntegerDist]
  rcases le_total (Int.fract x) (1 / 2) with h | h
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

theorem roundTiesToEven_eq_of_lt_half {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) :
    roundTiesToEven x = k := by
  have hk : |(roundTiesToEven x : ℝ) - k| < 1 := by
    refine (abs_sub_le _ x _).trans_lt ?_
    rw [abs_sub_comm _ x]
    linarith [abs_sub_roundTiesToEven x]
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hk))

/-- Stability modulo n permits an integer shift by n*k. The strict gap
prevents ties on both sides, so the parity of n is immaterial. -/
theorem roundTiesToEven_modEq_of_lt_halfIntegerDist {x y : ℝ} {n k : ℤ}
    (h : |x - (y + (n : ℝ) * k)| < halfIntegerDist x) :
    roundTiesToEven x ≡ roundTiesToEven y [ZMOD n] := by
  have hy : roundTiesToEven y = roundTiesToEven x - n * k := by
    apply roundTiesToEven_eq_of_lt_half
    rw [Int.cast_sub, Int.cast_mul,
      show y - ((roundTiesToEven x : ℝ) - n * k) =
        y + (n : ℝ) * k - roundTiesToEven x by ring]
    refine (abs_sub_le _ x _).trans_lt ?_
    rw [abs_sub_comm _ x]
    linarith [abs_sub_roundTiesToEven_add_halfIntegerDist x]
  rw [Int.modEq_iff_dvd, hy]
  exact ⟨-k, by ring⟩

/-- For a signed numerator, the ordinary nonnegative residue gives the exact gap. -/
theorem halfIntegerDist_div_natCast (t : ℤ) {m : ℕ} (hm : 0 < m) :
    halfIntegerDist ((t : ℝ) / m) =
      |2 * ((t % (m : ℤ) : ℤ) : ℝ) - m| / (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have he : ((t % (m : ℤ) : ℤ) : ℝ) + m * (((t / m : ℤ) : ℝ)) = t := by
    exact_mod_cast Int.emod_add_mul_ediv t m
  rw [halfIntegerDist, Int.fract, Int.floor_div_natCast, Int.floor_intCast,
    ← abs_of_pos (show (0 : ℝ) < 2 * m by positivity), ← abs_div]
  congr 1
  field_simp
  linarith

end RSFBase

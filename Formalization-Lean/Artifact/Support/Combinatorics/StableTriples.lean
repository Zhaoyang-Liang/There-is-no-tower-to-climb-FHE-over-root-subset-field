import Artifact.Support.Combinatorics.PeriodCounts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Stable triples and the number of exact-period pairs -/

namespace RSFBase

variable {q a b c : ℕ}

/-- The root-pair estimate bounds the number of roots over any extension. -/
theorem lt_sqrt_add_half_of_pair_count (hq : 2 ≤ q) (ha : a * (a - 1) ≤ q - 2) :
    (a : ℝ) < Real.sqrt q + 1 / 2 := by
  have he : a ^ 2 = a * (a - 1) + a := by
    cases a with
    | zero => simp
    | succ a => simp only [Nat.succ_sub_one]; ring
  have h : (a : ℝ) ^ 2 + 2 ≤ q + (a : ℝ) := by
    exact_mod_cast (show a ^ 2 + 2 ≤ q + a by omega)
  by_contra! hn
  have hi := pow_le_pow_left₀ (Real.sqrt_nonneg (q : ℝ))
    (show Real.sqrt q ≤ (a : ℝ) - 1 / 2 by linarith) 2
  rw [Real.sq_sqrt (by positivity)] at hi
  linarith

theorem le_of_pair_count_sq (hq : 2 ≤ q) (hb : b * (b - 1) ≤ q ^ 2 - 2) : b ≤ q := by
  by_contra! hn
  have hpow : 2 ≤ q ^ 2 := (Nat.le_trans hq (by nlinarith))
  have h := Nat.mul_le_mul (show q ≤ b by omega) (show q ≤ b - 1 by omega)
  rw [← sq] at h
  omega

/-- Three fixed labels, or a fixed label and a two-cycle, or a three-cycle.
The possible repeated root is allowed one additional fixed label. -/
def stableTripleBound (a b c : ℕ) : ℕ :=
  (a + 1).choose 3 + (a + 1) * ((b - a) / 2) + (c - a) / 3

/-- Integer form of the stable-triple estimate, before taking square roots. -/
theorem six_mul_stableTripleBound_le (ha : a * (a - 1) ≤ q - 2) (hb : b ≤ q) (c : ℕ) :
    6 * stableTripleBound a b c ≤ (a + 1) * ((q - 2) + 3 * q) + 2 * c := by
  have hc : 6 * (a + 1).choose 3 = (a + 1) * (a * (a - 1)) := by
    rw [show 6 = Nat.factorial 3 from rfl, ← Nat.descFactorial_eq_factorial_mul_choose]
    rw [Nat.descFactorial_succ _ 2, Nat.descFactorial_succ _ 1,
      Nat.descFactorial_succ _ 0, Nat.descFactorial_zero, Nat.sub_zero,
      Nat.add_sub_cancel, show a + 1 - 2 = a - 1 by omega]
    ring
  have h1 := Nat.mul_le_mul_left (a + 1) ha
  have h2 := Nat.mul_le_mul_left (a + 1) (show 2 * ((b - a) / 2) ≤ q by omega)
  have h3 : 3 * ((c - a) / 3) ≤ c := by omega
  unfold stableTripleBound
  linarith

/-- For q ≥ 3, the root-pair bounds in the three extensions force the
stable-triple count below q·√q + q. -/
theorem stableTripleBound_lt (hq : 3 ≤ q) (ha : a * (a - 1) ≤ q - 2)
    (hb : b * (b - 1) ≤ q ^ 2 - 2) (hc : c * (c - 1) ≤ q ^ 3 - 2) :
    (stableTripleBound a b c : ℝ) < q * Real.sqrt q + q := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have ha' := lt_sqrt_add_half_of_pair_count (by omega : 2 ≤ q) ha
  have hb' := le_of_pair_count_sq (by omega : 2 ≤ q) hb
  have hc' := lt_sqrt_add_half_of_pair_count
    (show 2 ≤ q ^ 3 from le_trans (by decide : 2 ≤ 3 ^ 3) (Nat.pow_le_pow_left hq _)) hc
  rw [Nat.cast_pow, pow_succ, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hc'
  have hu : 6 * (stableTripleBound a b c : ℝ) ≤
      ((a : ℝ) + 1) * (((q - 2 : ℕ) : ℝ) + 3 * q) + 2 * c := by
    exact_mod_cast six_mul_stableTripleBound_le ha hb' c
  rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat] at hu
  have hv := mul_lt_mul_of_pos_right ha' (show 0 < (q : ℝ) - 2 + 3 * q by linarith)
  linarith [Real.sqrt_nonneg (q : ℝ)]


/-- The all-pairs bound, also valid in the endpoint case q = 3. -/
theorem stableTripleBound_lt_sq (hq : 3 ≤ q) (ha : a * (a - 1) ≤ q - 2)
    (hb : b * (b - 1) ≤ q ^ 2 - 2) (hc : c * (c - 1) ≤ q ^ 3 - 2) :
    stableTripleBound a b c < q ^ 2 := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : Real.sqrt q < (q : ℝ) - 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α := ℝ) q)]
  have hf := mul_lt_mul_of_pos_left hs (show (0 : ℝ) < q by linarith)
  have ht := stableTripleBound_lt hq ha hb hc
  exact_mod_cast (show (stableTripleBound a b c : ℝ) < (q : ℝ) ^ 2 by linarith)

/-- For q at least 5, the stable triples use less than seven eighths of all pairs. -/
theorem eight_mul_stableTripleBound_lt (hq : 5 ≤ q) (ha : a * (a - 1) ≤ q - 2)
    (hb : b * (b - 1) ≤ q ^ 2 - 2) (hc : c * (c - 1) ≤ q ^ 3 - 2) :
    8 * stableTripleBound a b c < 7 * q ^ 2 := by
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : Real.sqrt q < (q : ℝ) / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α := ℝ) q)]
  have hu := mul_lt_mul_of_pos_right
    (show 8 * (Real.sqrt q + 1) < 7 * (q : ℝ) by linarith) (show (0 : ℝ) < q by linarith)
  have ht := stableTripleBound_lt (by omega : 3 ≤ q) ha hb hc
  exact_mod_cast (show 8 * (stableTripleBound a b c : ℝ) < 7 * (q : ℝ) ^ 2 by linarith)

/-- If p ≥ 3, exact-period pairs suffice for the stable triples over every
extension degree s. When s = 1 there are no shorter positive periods. -/
theorem stableTripleBound_add_short_period_lt {p s N t : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    (ha : a * (a - 1) ≤ p ^ s - 2) (hb : b * (b - 1) ≤ (p ^ s) ^ 2 - 2)
    (hc : c * (c - 1) ≤ (p ^ s) ^ 3 - 2) (hN : N ≤ stableTripleBound a b c)
    (ht : t ≤ ∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ 2) : N + t < (p ^ s) ^ 2 := by
  rcases hs.eq_or_lt with hs | hs
  · subst s
    simp only [Finset.Ico_self, Finset.sum_empty, Nat.le_zero] at ht
    rw [ht, add_zero]
    exact hN.trans_lt (stableTripleBound_lt_sq (by simpa using hp) ha hb hc)
  have hq : 5 ≤ p ^ s := calc
    5 ≤ 3 ^ 2 := by decide
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
    _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs
  have hu := eight_mul_stableTripleBound_lt hq ha hb hc
  have hh := (Nat.mul_le_mul_left 8 ht).trans_lt (short_period_sum_lt hp (le_refl 2) s)
  omega

end RSFBase

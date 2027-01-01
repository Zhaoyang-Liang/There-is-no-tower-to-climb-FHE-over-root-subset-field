import Artifact.Support.Analysis.LaurentVector
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer certificates for Laurent series on a narrow annulus -/

namespace RSFBase.LaurentVector

/-- Integer weighted mass beginning at offset i. A coefficient at offset
i has exponent i − d and weight 520000 plus the absolute exponent. -/
def weightedMassAux (d i : ℕ) : List ℤ → ℕ
  | [] => 0
  | x :: xs => x.natAbs * (520000 + Nat.dist i d) + weightedMassAux d (i + 1) xs

def weightedMass (d : ℕ) (a : List ℤ) : ℕ := weightedMassAux d 0 a

variable {d i j : ℕ} {a : List ℤ} {w : ℂ}

/-- On the required range, a linear weight dominates the radial growth. -/
theorem annulus_pow_le (hj : j ≤ 512) :
    (1 + 32 / 2 ^ 24 : ℝ) ^ j ≤ 1 + (j : ℝ) / 520000 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : j ≤ 512 := Nat.le_of_succ_le hj
    have h' : (j : ℝ) ≤ 512 := by exact_mod_cast h
    rw [pow_succ, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right (ih h) (by norm_num)).trans ?_
    linarith only [h']

/-- Cancel common powers before taking the radius estimate. This also
works at zero with the total inverse convention. -/
theorem norm_shifted_power_le (hij : Nat.dist i d ≤ 512)
    (hw : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hwi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24) :
    ‖(w⁻¹) ^ d * w ^ i‖ ≤ 1 + (Nat.dist i d : ℝ) / 520000 := by
  have hcancel (n : ℕ) : ‖(w⁻¹) ^ n * w ^ n‖ ≤ 1 := by
    rw [inv_pow]
    by_cases h : w ^ n = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h, norm_one]
  refine le_trans ?_ (annulus_pow_le hij)
  rcases le_total i d with h | h
  · have he : (w⁻¹) ^ d * w ^ i = (w⁻¹) ^ (d - i) * ((w⁻¹) ^ i * w ^ i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    rw [he, Nat.dist_eq_sub_of_le h, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hcancel i)).trans ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hwi _
  · have he : (w⁻¹) ^ d * w ^ i = w ^ (i - d) * ((w⁻¹) ^ d * w ^ d) := by
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel h]
    rw [he, Nat.dist_eq_sub_of_le_right h, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hcancel d)).trans ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw _

theorem norm_horner_le_weightedMassAux (hd : d ≤ 512) (ha : i + a.length ≤ d + 513)
    (hw : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hwi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24) :
    ‖((w⁻¹) ^ d * w ^ i) * horner w a‖ ≤ (weightedMassAux d i a : ℝ) / 520000 := by
  induction a generalizing i with
  | nil => simp [horner, weightedMassAux]
  | cons x xs ih =>
    rw [List.length_cons] at ha
    have hij : Nat.dist i d ≤ 512 := by rw [Nat.dist]; omega
    rw [horner, mul_add, ← mul_assoc _ w, mul_assoc ((w⁻¹) ^ d) (w ^ i) w, ← pow_succ,
      weightedMassAux, Nat.cast_add, add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih (i := i + 1) (by omega)))
    have hx : (x.natAbs : ℝ) = |(x : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [norm_mul, Complex.norm_intCast, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hx]
    exact (mul_le_mul_of_nonneg_right (norm_shifted_power_le hij hw hwi)
      (abs_nonneg (x : ℝ))).trans_eq (by ring)

/-- Bound the Laurent evaluation by a single exact integer sum. -/
theorem norm_eval_le_weightedMass (hd : d ≤ 512) (ha : a.length ≤ d + 513)
    (hw : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hwi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24) :
    ‖eval d a w‖ ≤ (weightedMass d a : ℝ) / 520000 := by
  simpa only [eval, weightedMass, pow_zero, mul_one] using
    norm_horner_le_weightedMassAux (a := a) (i := 0) hd (by simpa using ha) hw hwi

theorem weightedMassAux_le (hd : d ≤ 512) (ha : i + a.length ≤ d + 513) :
    weightedMassAux d i a ≤ 520512 * mass a := by
  induction a generalizing i with
  | nil => simp [weightedMassAux, mass]
  | cons x xs ih =>
    rw [List.length_cons] at ha
    have hij : 520000 + Nat.dist i d ≤ 520512 := by rw [Nat.dist]; omega
    have hm : mass (x :: xs) = x.natAbs + mass xs := by simp [mass]
    rw [weightedMassAux, hm, Nat.mul_add 520512, Nat.mul_comm x.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hij) (ih (i := i + 1) (by omega))

theorem weightedMass_le (hd : d ≤ 512) (ha : a.length ≤ d + 513) :
    weightedMass d a ≤ 520512 * mass a :=
  weightedMassAux_le (i := 0) hd (by simpa using ha)

/-- The unweighted estimate suffices for terms with a larger error budget. -/
theorem norm_eval_le_mass (hd : d ≤ 512) (ha : a.length ≤ d + 513)
    (hw : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hwi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24) :
    ‖eval d a w‖ ≤ 2 * (mass a : ℝ) := by
  refine (norm_eval_le_weightedMass hd ha hw hwi).trans ?_
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 520000)]
  have h : (weightedMass d a : ℝ) ≤ 520512 * (mass a : ℝ) := by
    exact_mod_cast weightedMass_le hd ha
  linarith only [h, Nat.cast_nonneg (α := ℝ) (mass a)]

end RSFBase.LaurentVector

import Artifact.Support.Analysis.LaurentCertificate
import Artifact.Support.Analysis.LaurentApprox

/-! # From a fixed-point Laurent enclosure to the certified entry error -/

namespace RSF
open RSFBase.LaurentVector

/-- Align the lowest exponent with the reference list before subtracting.
The first term accounts for the accumulated enclosure error. -/
def deviation (a : Approx) (c : List ℤ) : ℕ :=
  520000 * a.err + weightedMass 180 (add (pad (180 - a.lo) a.coeff) (smul (-1) c))

variable {a : Approx} {c : List ℤ} {w F e : ℂ} {N D : ℕ}

private theorem norm_sub_reference_le_deviation
    (ha : a.lo ≤ 180) (hA : a.coeff.length ≤ a.lo + 513) (hc : c.length ≤ 693)
    (hw : w ≠ 0) (hwr : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hwi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24)
    (henc : a.Encloses (2 ^ 256) w F) (hok : a.ok = true) :
    ‖F - eval 180 c w / (2 ^ 256 : ℂ)‖ ≤ (deviation a c : ℝ) / (520000 * 2 ^ 256) := by
  let b := add (pad (180 - a.lo) a.coeff) (smul (-1) c)
  have hb : b.length ≤ 180 + 513 := by
    unfold b
    rw [length_add, pad, List.length_append, List.length_replicate,
      smul, List.length_map]
    omega
  have hpad : eval 180 (pad (180 - a.lo) a.coeff) w = eval a.lo a.coeff w := by
    simpa only [Nat.add_sub_of_le ha] using eval_pad a.lo (180 - a.lo) a.coeff hw
  have hdiff : eval 180 b w = eval a.lo a.coeff w - eval 180 c w := by
    unfold b
    rw [eval_add, hpad, eval_smul, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg]
  have hm := norm_eval_le_weightedMass (by decide : 180 ≤ 512) hb hwr hwi
  rw [hdiff] at hm
  have hF := henc hok
  rw [Nat.cast_pow, Nat.cast_ofNat] at hF
  have he : F - eval 180 c w / (2 ^ 256 : ℂ) =
      ((2 ^ 256 : ℂ) * F - eval 180 c w) / (2 ^ 256 : ℂ) := by
    rw [sub_div, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ^ 256 ≠ 0)]
  rw [he, norm_div, norm_pow, Complex.norm_ofNat, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hF hm)).trans_eq ?_
  change (a.err : ℝ) + (weightedMass 180 b : ℝ) / 520000 =
    (((520000 * a.err + weightedMass 180 b : ℕ) : ℝ) / 520000)
  push_cast
  ring

private theorem deviation_fraction_le {u : ℕ}
    (hdev : u * (10 ^ 18 * D) + 2 * D * (520000 * 2 ^ 256) ≤
      N * (520000 * 2 ^ 256 * 10 ^ 18)) (hD : 0 < D) :
    (u : ℝ) / (520000 * 2 ^ 256) + 2 / 10 ^ 18 ≤ (N : ℝ) / D := by
  have he : (u : ℝ) * (10 ^ 18 * D) + 2 * D * (520000 * 2 ^ 256) ≤
      (N : ℝ) * (520000 * 2 ^ 256 * 10 ^ 18) := by exact_mod_cast hdev
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hD)]
  refine le_trans (le_of_eq ?_) he
  ring

/-- A single natural-number comparison combines the coefficient discrepancy,
the arithmetic enclosure and the separate exponential approximation error. -/
theorem eval_error_of_deviation
    (ha : a.lo ≤ 180) (hA : a.coeff.length ≤ a.lo + 513) (hc : c.length ≤ 693)
    (hw : w ≠ 0) (hwr : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hwi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24)
    (henc : a.Encloses (2 ^ 256) w F) (hok : a.ok = true)
    (href : ‖eval 180 c w / (2 ^ 256 : ℂ) - e‖ ≤ (2 : ℝ) / 10 ^ 18)
    (hdev : deviation a c * (10 ^ 18 * D) + 2 * D * (520000 * 2 ^ 256) ≤
      N * (520000 * 2 ^ 256 * 10 ^ 18)) (hD : 0 < D) :
    ‖F - e‖ ≤ (N : ℝ) / D := by
  have h := norm_sub_reference_le_deviation ha hA hc hw hwr hwi henc hok
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h href).trans (deviation_fraction_le hdev hD))

end RSF

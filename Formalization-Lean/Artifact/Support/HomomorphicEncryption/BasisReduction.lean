import Artifact.Support.NumberTheory.BalancedDigits
import Artifact.Support.HomomorphicEncryption.PhaseArithmetic

/-! # Coordinatewise centered reduction for phase formulas -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {ι R : Type*} [CommRing R] [Finite ι] (b : Basis ι ℤ R)

/-- The representative function obtained by centering each basis coordinate. -/
def basisReduction : Reduction R where
  rep := basisCenter b
  dvd_sub := dvd_basisCenter_sub b

@[simp] theorem basisReduction_apply (L : ℕ) (x : R) :
    basisReduction b L x = basisCenter b L x := rfl

/-- The prescribed number of balanced digits reconstructs the representative
as an equality in the original ring. -/
theorem basisReduction_digit_sum {G L : ℕ} (hL : Odd L) (hG : Odd G) (hG3 : 3 ≤ G) (x : R) :
    (∑ j : Fin (Nat.clog G L), (G : R) ^ j.val *
      basisDigit b G (basisReduction b L x) j.val) = basisReduction b L x :=
  basisDigit_sum_center b hL hG (Nat.le_pow_clog (by omega) L) x

end RSFBase.HomomorphicEncryption

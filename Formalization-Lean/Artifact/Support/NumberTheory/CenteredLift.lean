import Artifact.Support.NumberTheory.BalancedDigits
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Int

/-! # Centered representatives in a finite integral basis -/

namespace RSFBase
open Module

variable {ι R : Type*} {L : ℕ}

/-- Coordinatewise centering is the strict supremum-norm condition. -/
theorem BasisCentered.iff_norm_lt [AddCommGroup R] [Fintype ι] (b : Basis ι ℤ R)
    (hL : 0 < L) (x : R) :
    BasisCentered b L x ↔ ‖b.equivFun x‖ < (L : ℝ) / 2 := by
  rw [pi_norm_lt_iff (by positivity : (0 : ℝ) < (L : ℝ) / 2)]
  apply forall_congr'
  intro i
  rw [Basis.equivFun_apply, Int.norm_eq_abs, lt_div_iff₀ (by norm_num), mul_comm, IsCentered]
  norm_cast

section Ring
variable [CommRing R] [Finite ι] (b : Basis ι ℤ R) {x y : R}

/-- Characterization of a centered representative, including its residue. -/
theorem basisCenter_eq_iff (hL : Odd L) :
    basisCenter b L x = y ↔ BasisCentered b L y ∧ (L : R) ∣ x - y := by
  constructor
  · rintro rfl
    refine ⟨basisCenter_bound b hL x, ?_⟩
    rw [← neg_sub, dvd_neg]
    exact dvd_basisCenter_sub b L x
  · rintro ⟨hy, hxy⟩
    rw [basisCenter_eq_of_dvd b hxy, basisCenter_eq_self b hL hy]

/-- Once the residue is known, exact recovery is equivalent to centering. -/
theorem basisCenter_eq_iff_of_dvd (hL : Odd L) (hxy : (L : R) ∣ x - y) :
    basisCenter b L x = y ↔ BasisCentered b L y := by
  rw [basisCenter_eq_iff b hL, and_iff_left hxy]

theorem basisCenteredLift_eq_iff (hL : Odd L) (z : R ⧸ Ideal.span {(L : R)}) :
    basisCenteredLift b L z = y ↔
      BasisCentered b L y ∧ z = Ideal.Quotient.mk (Ideal.span {(L : R)}) y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [basisCenteredLift_mk, basisCenter_eq_iff b hL, Ideal.Quotient.eq, Ideal.mem_span_singleton]

end Ring

/-- No wraparound in the integral basis, in the supremum norm. -/
theorem basisCenter_eq_iff_norm_lt [CommRing R] [Fintype ι] (b : Basis ι ℤ R)
    (hL : Odd L) {x y : R} (hxy : (L : R) ∣ x - y) :
    basisCenter b L x = y ↔ ‖b.equivFun y‖ < (L : ℝ) / 2 :=
  (basisCenter_eq_iff_of_dvd b hL hxy).trans (BasisCentered.iff_norm_lt b hL.pos y)

end RSFBase

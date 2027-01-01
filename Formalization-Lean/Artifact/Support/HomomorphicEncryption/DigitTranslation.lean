import Artifact.Support.HomomorphicEncryption.DoubleRounding
import Artifact.Support.NumberTheory.QuotientCharacteristic

/-! # Translation after division by an odd integer -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R ι : Type*} [CommRing R] [Finite ι] (b : Basis ι ℤ R) {q d : ℕ}

/-- Every positive modulus gives a finite quotient of a ring with a finite integral
basis. The modulus can be composite. -/
abbrev residueFintype (hq : 0 < q) : Fintype (R ⧸ Ideal.span {(q : R)}) := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ := Fintype.ofFinite ι
  let _ := quotientModAlgebra q R
  exact Fintype.ofEquiv (ι → ZMod q) (quotientBasis q b).equivFun.toEquiv.symm

/-- If A represents A₀ + dU modulo dq, then the numerator changes by d times
WU plus a multiple of dq. Oddness permits shifting before the rounding. -/
theorem projectRow_upper_digit (hd : Odd d) (B W : R) {A A₀ U : R}
    (hA : ((d * q : ℕ) : R) ∣ A - (A₀ + (d : R) * U)) :
    (q : R) ∣ projectRow b 1 d (B + W * A) - (projectRow b 1 d (B + W * A₀) + W * U) := by
  obtain ⟨t, ht⟩ := hA
  have ha : A = A₀ + (d : R) * U + ((d * q : ℕ) : R) * t := by
    rw [← ht, add_sub_cancel]
  have he : B + W * A =
      B + W * A₀ + (d : R) * (W * U + (q : R) * (W * t)) := by
    rw [ha, Nat.cast_mul]
    ring
  refine ⟨W * t, ?_⟩
  rw [he, projectRow_div_shift b hd]
  ring

/-- Equality of the centered outputs, for arbitrary representatives of both digits. -/
theorem centered_upper_digit (hd : Odd d) (B W : R) {A A₀ U : R}
    (hA : ((d * q : ℕ) : R) ∣ A - (A₀ + (d : R) * U)) :
    basisCenter b q (projectRow b 1 d (B + W * A)) =
      basisCenter b q (projectRow b 1 d (B + W * A₀) + W * U) :=
  basisCenter_eq_of_dvd b (projectRow_upper_digit b hd B W hA)

/-- The output class is an affine function of the upper digit in R/qR. -/
theorem residue_upper_digit (hd : Odd d) (B W : R) {A A₀ : R}
    (U : R ⧸ Ideal.span {(q : R)})
    (hA : ((d * q : ℕ) : R) ∣ A - (A₀ + (d : R) * basisCenteredLift b q U)) :
    let π := Ideal.Quotient.mk (Ideal.span {(q : R)})
    π (basisCenter b q (projectRow b 1 d (B + W * A))) =
      π (projectRow b 1 d (B + W * A₀)) + π W * U := by
  intro π
  rw [centered_upper_digit b hd B W hA]
  unfold π
  rw [mk_basisCenter, map_add, map_mul, mk_basisCenteredLift]

end RSFBase.HomomorphicEncryption

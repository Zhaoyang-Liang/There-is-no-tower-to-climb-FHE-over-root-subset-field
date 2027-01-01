import Artifact.Support.HomomorphicEncryption.RescaleLift

/-! # The two product procedures agree at the same key level -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R K κ : Type*} [CommRing R] [Field K] [CharZero K] [Finite κ]
  (b : Basis κ ℤ R) {P Q L p n : ℕ}

/-- The same key level supplies precisely the original square coefficient. -/
theorem projectRow_same (hL : 0 < L) (x : R) : projectRow b L L x = x := by
  apply b.ext_elem
  intro i
  rw [repr_projectRow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hL.ne')]
  apply roundTiesToEven_eq_of_lt_half
  rw [sub_self, abs_zero]
  norm_num

/-- Common denominator of the two terms of a joint component. -/
theorem joint_fraction_same (hP : 0 < P) (hp : 0 < p) (hn : 0 < n) (h : p * n = L)
    (z A : K) :
    (n : K) * z / L + (n : K) * A / ((P : K) * L) =
      ((P : K) * z + A) / ((P : K) * p) := by
  subst L
  have hP' : (P : K) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Nat.cast_mul]
  field_simp

theorem jointInput_same (φ : R →+* K) (hP : 0 < P) (hp : 0 < p) (hL : 0 < L)
    (hpL : p ∣ L) (z : R × R × R) (A : R × R) :
    jointInput φ P L L (L / p) z A = pairDiv φ (P * p) (jointNumerator P (z.1, z.2.1) A) := by
  have hn := Nat.div_pos (Nat.le_of_dvd hL hpL) hp
  simp only [jointInput, pairDiv, jointNumerator, map_add, map_mul, map_natCast,
    Nat.cast_mul, joint_fraction_same hP hp hn (Nat.mul_div_cancel' hpL)]

theorem jointRounded_same (hP : 0 < P) (hp : 0 < p) (hL : 0 < L)
    (hpL : p ∣ L) (z A : R) :
    jointRounded b (L / p) L (P * L) z A =
      basisCenter b (L / p) (projectRow b 1 (P * p) ((P : R) * z + A)) := by
  have hn := Nat.div_pos (Nat.le_of_dvd hL hpL) hp
  apply b.ext_elem
  intro i
  rw [repr_jointRounded, repr_basisCenter, repr_projectRow, jointArg,
    show (P : R) = ((P : ℤ) : R) by simp, ← zsmul_eq_mul, map_add, Finsupp.add_apply,
    map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_one, one_mul,
    joint_fraction_same hP hp hn (Nat.mul_div_cancel' hpL)]

/-- The raw accumulator with only the square target. -/
def publicSquareAccumulator (P Q G L : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q)
    (x : R) (E : PublicRows R Unit P Q G) : R × R :=
  publicAccumulator b P Q G L hQ hLQ (fun _ => Ideal.Quotient.mk _ x) E

theorem publicRelinRescale_same (hP : 0 < P) (hQ : Odd Q) (hLQ : L ∣ Q) (hpL : p ∣ L)
    (G : ℕ) (z : R × R × R) (E : PublicRows R Unit P Q G) :
    publicRelinRescale b P Q G L L (L / p) hQ hLQ z E =
      jointRoundPair b L P p (z.1, z.2.1) (publicSquareAccumulator b P Q G L hQ hLQ z.2.2 E) := by
  have hL := (hQ.of_dvd_nat hLQ).pos
  have hp := ((hQ.of_dvd_nat hLQ).of_dvd_nat hpL).pos
  simp only [publicRelinRescale, projectRow_same b hL, jointRounded_same b hP hp hL hpL,
    jointRoundPair, divideAndRound, jointNumerator, publicSquareAccumulator]

/-- The extra centering between the two public operations is idempotent. -/
theorem rescale_publicRelinearize (P Q G L p : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q)
    (z : R × R × R) (E : PublicRows R Unit P Q G) :
    rescaleRepresentatives b L p (publicRelinearize b P Q G L hQ hLQ z E) =
      separateRoundPair b L P p (z.1, z.2.1) (publicSquareAccumulator b P Q G L hQ hLQ z.2.2 E) := by
  have he (x : R) : basisCenter b L (basisCenter b L x) = basisCenter b L x :=
    basisCenter_eq_of_dvd b (dvd_basisCenter_sub b L x)
  simp only [rescaleRepresentatives, publicRescale, publicRelinearize, publicKeySwitch,
    separateRoundPair, publicSquareAccumulator, basisCenteredLift_mk, reducePair, basisReduction_apply, he]

/-- Equality of the two public output ciphertexts at n = L/p and L' = L. -/
theorem publicRelinearize_rescale_eq_joint (hP : Odd P) (hQ : Odd Q) (hLQ : L ∣ Q)
    (hpL : p ∣ L) (G : ℕ) (z : R × R × R) (E : PublicRows R Unit P Q G) :
    rescaleRepresentatives b L p (publicRelinearize b P Q G L hQ hLQ z E) =
      publicRelinRescale b P Q G L L (L / p) hQ hLQ z E := by
  rw [rescale_publicRelinearize, publicRelinRescale_same b hP.pos hQ hLQ hpL,
    separateRoundPair_eq_joint b hP ((hQ.of_dvd_nat hLQ).of_dvd_nat hpL) hpL]

end RSFBase.HomomorphicEncryption

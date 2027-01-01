import Artifact.Support.Analysis.DoubleRounding
import Artifact.Support.HomomorphicEncryption.CoordinateOperations

/-! # Separate and joint rounding in a finite integral basis -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R κ : Type*} [CommRing R] [Finite κ] (b : Basis κ ℤ R) {p P L : ℕ}

/-- Division and rounding commute with translation by a multiple of an odd divisor. -/
theorem projectRow_div_shift (hp : Odd p) (z t : R) :
    projectRow b 1 p (z + (p : R) * t) = projectRow b 1 p z + t := by
  apply b.ext_elem
  intro i
  rw [show (p : R) = ((p : ℤ) : R) by simp, ← zsmul_eq_mul]
  simp only [repr_projectRow, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul, Nat.cast_one, one_mul]
  exact roundTiesToEven_div_odd_shift hp _ _

/-- The exact two-step identity before reducing the output modulo L/p. -/
theorem projectRow_double (hP : Odd P) (hp : Odd p) (z A : R) :
    projectRow b 1 p (z + projectRow b 1 P A) =
      projectRow b 1 (P * p) ((P : R) * z + A) := by
  apply b.ext_elem
  intro i
  rw [repr_projectRow, repr_projectRow, map_add, Finsupp.add_apply, repr_projectRow,
    show (P : R) = ((P : ℤ) : R) by simp, ← zsmul_eq_mul, map_add, Finsupp.add_apply,
    map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [Nat.cast_one, one_mul]
  exact roundTiesToEven_double hP hp _ _

/-- The actual input to the last rounding, including the centerings in both operations. -/
def separateInput (L P : ℕ) (z A : R) : R :=
  basisCenter b L (z + basisCenter b L (projectRow b 1 P A))

theorem separateInput_dvd (L P : ℕ) (z A : R) :
    (L : R) ∣ separateInput b L P z A - (z + projectRow b 1 P A) := by
  rw [← residue_eq_iff, separateInput]
  simp only [map_add, ← basisReduction_apply, (basisReduction b).residue (dvd_refl L)]

/-- Dividing the input change by p leaves a multiple of L/p in the rounded output. -/
theorem projectRow_separateInput_dvd (hP : Odd P) (hp : Odd p) (hpL : p ∣ L) (z A : R) :
    ((L / p : ℕ) : R) ∣ projectRow b 1 p (separateInput b L P z A) -
      projectRow b 1 (P * p) ((P : R) * z + A) := by
  obtain ⟨t, ht⟩ := separateInput_dvd b L P z A
  have he : separateInput b L P z A = z + projectRow b 1 P A + (p : R) * (((L / p : ℕ) : R) * t) := by
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hpL, ← ht, add_sub_cancel]
  rw [he, projectRow_div_shift b hp, projectRow_double b hP hp, add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- Separate switching and scaling on the direct term and raw accumulator. -/
def separateRoundPair (L P p : ℕ) (D A : R × R) : R × R :=
  divideAndRound b (L / p) p (reducePair (basisReduction b) L (D + divideAndRound b L P A))

/-- The numerator of a joint rounding with direct term D. -/
def jointNumerator (P : ℕ) (D A : R × R) : R × R :=
  ((P : R) * D.1 + A.1, (P : R) * D.2 + A.2)

def jointRoundPair (L P p : ℕ) (D A : R × R) : R × R :=
  divideAndRound b (L / p) (P * p) (jointNumerator P D A)

/-- Equality is componentwise in the centered ring, before taking any phase. -/
theorem separateRoundPair_eq_joint (hP : Odd P) (hp : Odd p) (hpL : p ∣ L) (D A : R × R) :
    separateRoundPair b L P p D A = jointRoundPair b L P p D A := by
  exact Prod.ext (basisCenter_eq_of_dvd b (projectRow_separateInput_dvd b hP hp hpL D.1 A.1))
    (basisCenter_eq_of_dvd b (projectRow_separateInput_dvd b hP hp hpL D.2 A.2))

end RSFBase.HomomorphicEncryption

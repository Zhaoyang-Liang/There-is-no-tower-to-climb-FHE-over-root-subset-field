import Artifact.Support.HomomorphicEncryption.DoubleRounding

/-! # Equality of the exact residuals for two-step and joint rounding -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R K κ : Type*} [CommRing R] [Finite κ] [Field K] [CharZero K]
  (b : Basis κ ℤ R) {p P L : ℕ}

/-- Signed difference between the rounded integral element and the fraction. -/
def divResidual (φ : R →+* K) (p : ℕ) (z : R) : K :=
  φ (projectRow b 1 p z) - φ z / p

/-- Centering the numerator does not change this residual. -/
theorem divResidual_eq_of_dvd (φ : R →+* K) (hp : Odd p) {x y : R}
    (h : (p : R) ∣ x - y) : divResidual b φ p x = divResidual b φ p y := by
  obtain ⟨t, ht⟩ := h
  rw [sub_eq_iff_eq_add'.mp ht, divResidual, divResidual, projectRow_div_shift b hp, map_add,
    map_add, map_mul, map_natCast, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.pos.ne')]
  ring

/-- Applying the exact double-rounding theorem before subtracting the exact
fractions also identifies their signed residuals, with no quotient ambiguity. -/
theorem divResidual_double (φ : R →+* K) (hP : Odd P) (hp : Odd p) (hpL : p ∣ L)
    (z A : R) :
    divResidual b φ P A + (p : K) * divResidual b φ p (separateInput b L P z A) =
      (p : K) * divResidual b φ (P * p) ((P : R) * z + A) := by
  rw [divResidual_eq_of_dvd b φ hp (dvd_trans hpL.natCast (separateInput_dvd b L P z A))]
  simp only [divResidual, projectRow_double b hP hp, map_add, map_mul, map_natCast, Nat.cast_mul]
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hP' : (P : K) ≠ 0 := Nat.cast_ne_zero.mpr hP.pos.ne'
  field_simp
  ring

variable [IsDomain R] [CharZero R] [Algebra R K] [IsFractionRing R K]

theorem divResidual_eq_roundError (p : ℕ) (z : R) :
    divResidual b (algebraMap R K) p z =
      roundError (algebraMap R K) (basisRound b) (algebraMap R K z / p) := by
  rw [roundError, basisRound_div, divResidual]

/-- The switch rounding residual before adding the direct term. -/
def firstResidual (P : ℕ) (s : R) (A : R × R) : K :=
  pairError (algebraMap R K) (basisRound b) s (pairDiv (algebraMap R K) P A)

/-- The last residual of separate rescaling uses the centered components. -/
def secondResidual (L P p : ℕ) (s : R) (D A : R × R) : K :=
  pairError (algebraMap R K) (basisRound b) s
    (pairDiv (algebraMap R K) p (reducePair (basisReduction b) L (D + divideAndRound b L P A)))

/-- The last residual when the two divisions are combined. -/
def jointResidual (P p : ℕ) (s : R) (D A : R × R) : K :=
  pairError (algebraMap R K) (basisRound b) s
    (pairDiv (algebraMap R K) (P * p) (jointNumerator P D A))

/-- With the same direct term and raw accumulator, r_P + p r_p = p r_out. -/
theorem pairResidual_double (hP : Odd P) (hp : Odd p) (hpL : p ∣ L)
    (s : R) (D A : R × R) :
    firstResidual b P s A + (p : K) * secondResidual b L P p s D A =
      (p : K) * jointResidual b P p s D A := by
  let φ := algebraMap R K
  have h₀ := divResidual_double b φ hP hp hpL D.1 A.1
  have h₁ := divResidual_double b φ hP hp hpL D.2 A.2
  unfold φ at h₀ h₁
  simp only [divResidual_eq_roundError] at h₀ h₁
  simp only [firstResidual, secondResidual, jointResidual, pairError, pairDiv, jointNumerator,
    reducePair, divideAndRound, Prod.fst_add, Prod.snd_add, basisReduction_apply]
  simp only [separateInput] at h₀ h₁
  linear_combination h₀ + (algebraMap R K s) * h₁

end RSFBase.HomomorphicEncryption

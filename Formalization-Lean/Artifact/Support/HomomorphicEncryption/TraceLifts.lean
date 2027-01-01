import Artifact.Support.HomomorphicEncryption.DoubleResidual
import Artifact.Support.HomomorphicEncryption.TraceTerms
import Artifact.Support.HomomorphicEncryption.PublicOperations

/-! # A common integral output lift for both versions of a trace transform -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R K : Type*} [CommRing R] [Field K]

/-- A fractional expression congruent to an integral phase is itself the
image of an integral lift of that phase. No injectivity is needed here. -/
theorem Congr.exists_lift {φ : R →+* K} {n : ℕ} {x : R} {y : K}
    (h : Congr φ n (φ x) y) : ∃ z : R, (n : R) ∣ x - z ∧ φ z = y := by
  obtain ⟨a, ha⟩ := h
  refine ⟨x - (n : R) * a, ⟨a, by ring⟩, ?_⟩
  rw [map_sub, map_mul, map_natCast, ← ha, sub_sub_cancel]

variable {κ : Type*} [Finite κ] (b : Basis κ ℤ R)
variable [IsDomain R] [CharZero R] [CharZero K] [Algebra R K] [IsFractionRing R K]

/-- The two fractional expressions agree as field elements for identical
multipliers, direct terms and accumulators. -/
theorem separate_joint_identity {L P p : ℕ} (hP : Odd P) (hp : Odd p) (hpL : p ∣ L)
    (s : R) (D A : R × R) (Y X : R) :
    let φ := algebraMap R K
    (φ Y + (φ X / P + firstResidual b P s A)) / p + secondResidual b L P p s D A =
      φ Y / p + φ X / ((P : K) * p) + jointResidual b P p s D A := by
  intro φ
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hr : firstResidual b P s A / (p : K) + secondResidual b L P p s D A =
      jointResidual b P p s D A := by
    apply mul_left_cancel₀ hp'
    rw [mul_add, mul_div_cancel₀ _ hp', pairResidual_double b hP hp hpL]
  rw [add_div, add_div, div_div, add_assoc, add_assoc, hr, ← add_assoc]

/-- Combine the direct phase, public key switch and centered rescaling.
The same lift works for the joint computation. -/
theorem separate_joint_lift {L P p : ℕ} (hP : Odd P) (hp : Odd p) (hpL : p ∣ L)
    (s : R) (D A : R × R) (Y X T : R)
    (hD : (L : R) ∣ phase s D + T - Y)
    (hs : Congr (algebraMap R K) L (algebraMap R K (phase s (divideAndRound b L P A)))
      (algebraMap R K T + switchError (algebraMap R K) (basisRound b) P s A X)) :
    let φ := algebraMap R K
    ∃ y : R,
      ((L / p : ℕ) : R) ∣ phase s (separateRoundPair b L P p D A) - y ∧
      ((L / p : ℕ) : R) ∣ phase s (jointRoundPair b L P p D A) - y ∧
      φ y = (φ Y + (φ X / P + firstResidual b P s A)) / p + secondResidual b L P p s D A ∧
      φ y = φ Y / p + φ X / ((P : K) * p) + jointResidual b P p s D A := by
  intro φ
  have hsum : Congr φ L (φ (phase s (D + divideAndRound b L P A)))
      (φ Y + switchError φ (basisRound b) P s A X) := by
    rw [phase_add, map_add]
    refine (hs.add_left (φ (phase s D))).trans ?_
    rw [← add_assoc, ← map_add]
    exact (Congr.of_dvd_sub φ hD).add_right _
  have h := rescale_phase_congr (basisReduction b) (algebraMap R K) (basisRound b)
    L p hp.pos hpL s (D + divideAndRound b L P A) _ hsum
  rw [rescale_eq_divideAndRound] at h
  obtain ⟨y, hy, he⟩ := h.exists_lift
  refine ⟨y, hy, ?_, he, he.trans (separate_joint_identity b hP hp hpL s D A Y X)⟩
  rw [← separateRoundPair_eq_joint b hP hp hpL]
  exact hy

variable {B ι τ : Type*} [CommRing B] [Algebra R B] [Fintype ι] [Fintype τ]
  (σ : R →+* B) (tr : B →ₗ[R] R) (t : Basis τ R B)

/-- Convert the integral trace moments into the inputs to the public accumulator. -/
def traceAccumulator (P Q G L : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q) (w : ι → B)
    (c : ι → R × R) (E : PublicRows R τ P Q G) : R × R :=
  publicAccumulator b P Q G L hQ hLQ
    (fun j => Ideal.Quotient.mk _ (traceMoments σ tr t w c j)) E

/-- The exact digit-weighted sum, before application of any embedding. -/
def traceDigitSum (Q G L : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q) (w : ι → B)
    (c : ι → R × R) (e : τ → Fin (Nat.clog G Q) → R) : R :=
  digitError (digitVector b G L ∘ traceMoments σ tr t w c) (levelRows G hQ hLQ ∘ e)

/-- The public transform performs a single accumulation after collecting
all input blocks. Neither the secret nor the row discrepancies are arguments. -/
def traceOutput (P Q G L p : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q)
    (d : ι → R) (w : ι → B) (c : ι → R × R) (E : PublicRows R τ P Q G) : R × R :=
  separateRoundPair b L P p (traceDirect σ tr d w c) (traceAccumulator b σ tr t P Q G L hQ hLQ w c E)

/-- Starting from the actual rows and input phase lifts, derive a common
integral output lift and both of its exact fractional formulas. -/
theorem traceOutput_lift (P Q G L p : ℕ) (hP : Odd P) (hQ : Odd Q)
    (hG : Odd G) (hG3 : 3 ≤ G) (hLQ : L ∣ Q) (hpL : p ∣ L)
    (s : R) (d : ι → R) (w : ι → B) (c : ι → R × R) (y : ι → R)
    (hy : ∀ i, (L : R) ∣ phase s (c i) - y i)
    (a e : τ → Fin (Nat.clog G Q) → R) :
    let φ := algebraMap R K
    let E := evaluationRows P Q G s (traceTargets σ t s) a e
    let D := traceDirect σ tr d w c
    let A := traceAccumulator b σ tr t P Q G L hQ hLQ w c E
    let Y := traceTransform σ tr d w y
    let X := traceDigitSum b σ tr t Q G L hQ hLQ w c e
    ∃ z : R,
      ((L / p : ℕ) : R) ∣ phase s (traceOutput b σ tr t P Q G L p hQ hLQ d w c E) - z ∧
      ((L / p : ℕ) : R) ∣ phase s (jointRoundPair b L P p D A) - z ∧
      φ z = (φ Y + (φ X / P + firstResidual b P s A)) / p + secondResidual b L P p s D A ∧
      φ z = φ Y / p + φ X / ((P : K) * p) + jointResidual b P p s D A := by
  intro φ E D A Y X
  have hp := (hQ.of_dvd_nat hLQ).of_dvd_nat hpL
  exact separate_joint_lift (K := K) b hP hp hpL s D A Y X _
    (traceDirect_phase_lift σ tr t L d w c s y hy)
    (publicKeySwitch_phase (K := K) b P Q G L hP.pos hQ hG hG3 hLQ s
      (traceTargets σ t s) (traceMoments σ tr t w c) a e)

end RSFBase.HomomorphicEncryption

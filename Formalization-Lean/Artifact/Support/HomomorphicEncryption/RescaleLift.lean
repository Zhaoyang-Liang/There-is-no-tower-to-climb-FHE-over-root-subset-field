import Artifact.Support.HomomorphicEncryption.TraceEvaluation

/-! # Integral lifts for rescaling and arbitrary switching multipliers -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R K κ : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] [Finite κ]
  (b : Basis κ ℤ R)

/-- Apply the public rescaling operation to representatives via their residue classes. -/
def rescaleRepresentatives (L p : ℕ) (c : R × R) : R × R :=
  publicRescale b L p (Ideal.Quotient.mk _ c.1, Ideal.Quotient.mk _ c.2)

/-- L36, exact part. The rounded expression is an integral lift. After evaluation,
the difference at the new scale is exactly the signed rounding residual divided
by that scale. -/
theorem publicRescale_lift (L p : ℕ) (hp : 0 < p) (hpL : p ∣ L) (s : R) (c : R × R)
    (y : R) (hy : (L : R) ∣ phase s c - y) :
    let φ := algebraMap R K
    let C := rescaleRepresentatives b L p c
    let r := pairError φ (basisRound b) s (pairDiv φ p (reducePair (basisReduction b) L c))
    ∃ z : R, ((L / p : ℕ) : R) ∣ phase s C - z ∧ φ z = φ y / p + r ∧
      (basisCenter b (L / p) z = z → decrypt b (L / p) s C = z) ∧
      ∀ (f : K →+* ℂ) (Δ : ℝ), 0 < Δ →
        f (φ z) / ((Δ : ℂ) / p) - f (φ y) / Δ = (p : ℂ) * f r / Δ := by
  intro φ C r
  obtain ⟨z, hz, he⟩ := (publicRescale_phase (K := K) b L p hp hpL s c y hy).exists_lift
  refine ⟨z, hz, he, fun hc => (basisCenter_eq_of_dvd b hz).trans hc, ?_⟩
  intro f Δ hΔ
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hΔ' : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  change φ z = φ y / p + r at he
  rw [he, map_add, map_div₀, map_natCast]
  field_simp
  ring

/-- Divide an arbitrary accumulator whose integral target and weighted row
contribution have been collected. -/
theorem switch_congr_of_accumulator {L P : ℕ} (hP : 0 < P) (s : R) (A : R × R)
    (T X : R) (ha : ((P * L : ℕ) : R) ∣ phase s A - ((P : R) * T + X)) :
    let φ := algebraMap R K
    Congr φ L (φ (phase s (divideAndRound b L P A)))
      (φ T + switchError φ (basisRound b) P s A X) := by
  intro φ
  have h := (Congr.of_dvd_sub φ ha).div_left hP
  rw [map_add, map_mul, map_natCast, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hP.ne')] at h
  rw [← roundPair_pairDiv (K := K), switchError, ← add_assoc]
  refine (roundPair_phase _ _ _ _ _ _).trans ?_
  rw [phase_pairDiv]
  exact h.add_right _

/-- Arbitrary integral row multipliers need no prior digit reconstruction.
The target is the actual finite weighted sum used in the accumulator. -/
theorem switch_lift_arbitrary {ι : Type*} [Fintype ι] {ℓ : ℕ}
    (P Q G L : ℕ) (hP : 0 < P) (hLQ : L ∣ Q)
    (s : R) (F : ι → R) (d a e : ι → Fin ℓ → R) :
    let φ := algebraMap R K
    let A := accumulator (basisReduction b) P Q G L s F d a e
    let T := ∑ i, ∑ j, (G : R) ^ j.val * d i j * F i
    ∃ z : R, (L : R) ∣ phase s (divideAndRound b L P A) - z ∧
      φ z = φ T + (φ (digitError d e) / P + firstResidual b P s A) := by
  intro φ A T
  let H := fun i => ∑ j, (G : R) ^ j.val * d i j
  have h := accumulator_dvd_sub (basisReduction b) P Q G L hLQ s F H d a e (fun _ => rfl)
  have hT : target H F = T := by simp only [target, T, H, Finset.sum_mul]
  rw [hT] at h
  exact (switch_congr_of_accumulator (K := K) b hP s A T _ h).exists_lift

end RSFBase.HomomorphicEncryption

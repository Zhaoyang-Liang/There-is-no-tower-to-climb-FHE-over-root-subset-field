import Artifact.Support.HomomorphicEncryption.RawPhase
import Artifact.Support.HomomorphicEncryption.ProductLift

/-! # Transferring normalized product errors across rescaling

Public product formulas measure the change from the actual input phase.
The selected message lift can differ from that phase by a multiple of L.
A compensating multiple of the output modulus preserves the change.
-/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R : Type*} [CommRing R] {f : R →+* ℂ}
  {L n p : ℕ} {Δ Δ' : ℝ} {z y z' y' : R} {x ε A : ℂ}

/-- When the scales change in the same ratio as the moduli, one can use
an arbitrary input lift instead of the actual phase in the error formula. -/
theorem NormalizedLift.shift_output (h : NormalizedLift f L Δ z y x ε)
    (hΔ' : 0 < Δ') (hs : (n : ℝ) * Δ = (L : ℝ) * Δ') (hy' : (n : R) ∣ z' - y')
    (hA : f y' / (Δ' : ℂ) - f z / (Δ : ℂ) = A) :
    ∃ Y : R, NormalizedLift f n Δ' z' Y x (ε + A) := by
  obtain ⟨a, ha⟩ := h.congr
  have he : f z = (L : ℂ) * f a + f y := by
    rw [sub_eq_iff_eq_add.mp ha, map_add, map_mul, map_natCast]
  have he' : (n : ℂ) * f a / (Δ' : ℂ) = (L : ℂ) * f a / (Δ : ℂ) := by
    rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr hΔ'.ne')
      (Complex.ofReal_ne_zero.mpr h.pos.ne'), mul_right_comm, mul_right_comm _ (f a)]
    have hs' : (n : ℂ) * Δ = (L : ℂ) * Δ' := by exact_mod_cast hs
    rw [hs']
  refine ⟨y' - (n : R) * a, h.process hΔ' ?_ ?_⟩
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact dvd_add hy' (dvd_mul_right _ _)
  · rw [map_sub, map_mul, map_natCast, sub_div, he', ← sub_add_eq_sub_sub,
      ← add_div, ← he, hA]

/-- Use the joint product procedure's output scale and signed discrepancy. -/
theorem NormalizedLift.shift_joint (h : NormalizedLift f L Δ z y x ε)
    (hL : 0 < L) (hn : 0 < n) (hy' : (n : R) ∣ z' - y')
    (hA : f y' / ((n : ℂ) * Δ / L) - f z / (Δ : ℂ) = A) :
    ∃ Y : R, NormalizedLift f n (n * Δ / L) z' Y x (ε + A) := by
  have hΔ := h.pos
  refine h.shift_output (by positivity) ?_ hy' ?_
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hL.ne')]
  · simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using hA

/-- Specialization to division of both the modulus and the scale by p. -/
theorem NormalizedLift.shift_separate (h : NormalizedLift f L Δ z y x ε)
    (hp : 0 < p) (hpL : p ∣ L) (hy' : ((L / p : ℕ) : R) ∣ z' - y')
    (hA : f y' / ((Δ : ℂ) / p) - f z / (Δ : ℂ) = A) :
    ∃ Y : R, NormalizedLift f (L / p) (Δ / p) z' Y x (ε + A) := by
  have hΔ := h.pos
  refine h.shift_output (by positivity) ?_ hy' ?_
  · rw [← mul_div_assoc, eq_div_iff (Nat.cast_ne_zero.mpr hp.ne'),
      mul_right_comm, ← Nat.cast_mul, Nat.div_mul_cancel hpL]
  · simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using hA

section PublicProduct
variable {κ K : Type*} [Finite κ] (b : Basis κ ℤ R)
  [IsDomain R] [CharZero R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]

/-- The actual joint procedure preserves the chosen input message, with
the stated change of scale and the two signed evaluation discrepancies. -/
theorem publicProduct_joint_normalized (P Q G L L' n : ℕ) (hP : 0 < P) (hQ : Odd Q)
    (hG : Odd G) (hG3 : 3 ≤ G) (hL : 0 < L) (hL'Q : L' ∣ Q) (hn : 0 < n)
    (s : R) (z : R × R × R) (a e : Fin (Nat.clog G Q) → R) (g : K →+* ℂ)
    (h : NormalizedLift (g.comp (algebraMap R K)) L Δ (productPhase s z) y x ε) :
    let φ := algebraMap R K
    let E := squareRows P Q G s a e
    let c := projectRow b L' L z.2.2
    let X := squareDigitSum b Q G L' hQ hL'Q c e
    let A := publicSquareAccumulator b P Q G L' hQ hL'Q c E
    let C := publicRelinRescale b P Q G L L' n hQ hL'Q z E
    let ec := φ c - (L' : K) * φ z.2.2 / L
    let r := pairError φ (basisRound b) s (jointInput φ P L L' n z A)
    ∃ Y : R, NormalizedLift (g.comp φ) n (n * Δ / L) (phase s C) Y x
      (ε + ((L : ℂ) / ((L' : ℂ) * Δ) * (g ec * g (φ s) ^ 2 + g (φ X) / P) +
        (L : ℂ) / ((n : ℂ) * Δ) * g r)) := by
  obtain ⟨Y, hY, _, _, hA⟩ := publicProduct_joint_lift (K := K) b P Q G L L' n
    hP hQ hG hG3 hL hL'Q hn s z a e
  exact h.shift_joint hL hn hY (hA g Δ h.pos)

/-- The actual separate procedure adds its discrepancy to the error of
the chosen input lift. This also applies to a sum of raw products. -/
theorem publicProduct_separate_normalized (P Q G L p : ℕ) (hP : Odd P) (hQ : Odd Q)
    (hG : Odd G) (hG3 : 3 ≤ G) (hLQ : L ∣ Q) (hpL : p ∣ L)
    (s : R) (z : R × R × R) (a e : Fin (Nat.clog G Q) → R) (g : K →+* ℂ)
    (h : NormalizedLift (g.comp (algebraMap R K)) L Δ (productPhase s z) y x ε) :
    let φ := algebraMap R K
    let E := squareRows P Q G s a e
    let D := (z.1, z.2.1)
    let X := squareDigitSum b Q G L hQ hLQ z.2.2 e
    let A := publicSquareAccumulator b P Q G L hQ hLQ z.2.2 E
    let C := rescaleRepresentatives b L p (publicRelinearize b P Q G L hQ hLQ z E)
    let r₀ : K := firstResidual b P s A
    let r₁ : K := secondResidual b L P p s D A
    ∃ Y : R, NormalizedLift (g.comp φ) (L / p) (Δ / p) (phase s C) Y x
      (ε + (g (φ X) / P + g r₀ + (p : ℂ) * g r₁) / Δ) := by
  obtain ⟨Y, hY, _, _, _, _, hA⟩ := publicProduct_separate_lift (K := K) b P Q G L p
    hP hQ hG hG3 hLQ hpL s z a e
  exact h.shift_separate ((hQ.of_dvd_nat hLQ).of_dvd_nat hpL).pos hpL hY (hA g Δ h.pos).1

end PublicProduct
end RSFBase.HomomorphicEncryption

import Artifact.Support.NumberTheory.CenteredLift
import Artifact.Support.HomomorphicEncryption.BasisReduction

/-! # The phase and centered decryption of a fresh ciphertext

The public key relation is imposed only modulo the public key modulus.
The ciphertext can use any divisor of that modulus and any choice of
representatives. The final centering uses the chosen integral basis.
-/

namespace RSFBase.HomomorphicEncryption
open Module

variable {ι R : Type*} [CommRing R] {L Q : ℕ}

/-- Representatives of the sample with first component −a·s + e. -/
def publicKey (red : Reduction R) (Q : ℕ) (s a e : R) : R × R :=
  reducePair red Q (-a * s + e, a)

/-- Encryption at modulus L using a pair representing the public key. -/
def freshCiphertext (red : Reduction R) (L : ℕ) (pk : R × R) (μ u ξ₀ ξ₁ : R) : R × R :=
  reducePair red L (u * pk.1 + (μ + ξ₀), u * pk.2 + ξ₁)

/-- The additive discrepancy in the phase, including the public key error. -/
def freshError (s e u ξ₀ ξ₁ : R) : R := e * u + ξ₀ + ξ₁ * s

theorem publicKey_phase (red : Reduction R) (Q : ℕ) (s a e : R) :
    (Q : R) ∣ phase s (publicKey red Q s a e) - e := by
  have h := phase_reducePair red Q s (-a * s + e, a)
  rw [show phase s (-a * s + e, a) = e by simp only [phase]; ring] at h
  exact h

/-- Reducing from Q to L preserves the public key relation. Multiplying
that relation by u and adding the two fresh components gives the phase. -/
theorem fresh_phase (red : Reduction R) (hLQ : L ∣ Q) {s e : R} {pk : R × R}
    (hpk : (Q : R) ∣ phase s pk - e) (μ u ξ₀ ξ₁ : R) :
    (L : R) ∣ phase s (freshCiphertext red L pk μ u ξ₀ ξ₁) -
      (μ + freshError s e u ξ₀ ξ₁) := by
  let c : R × R := (u * pk.1 + (μ + ξ₀), u * pk.2 + ξ₁)
  have h := phase_reducePair red L s c
  have hkey : (L : R) ∣ phase s pk - e := dvd_trans hLQ.natCast hpk
  have he : phase s c - (μ + freshError s e u ξ₀ ξ₁) = (phase s pk - e) * u := by
    simp only [c, phase, freshError]
    ring
  rw [← sub_add_sub_cancel _ (phase s c), he]
  exact dvd_add h (dvd_mul_of_dvd_left hkey u)

noncomputable section

section Center
variable [Finite ι] (b : Basis ι ℤ R)

/-- Center the ciphertext phase in the given coordinates. -/
def decrypt (L : ℕ) (s : R) (c : R × R) : R := basisCenter b L (phase s c)

/-- The same operation on the quotient pair. -/
def decryptResidue (L : ℕ) (s : R)
    (c : (R ⧸ Ideal.span {(L : R)}) × (R ⧸ Ideal.span {(L : R)})) : R :=
  basisCenteredLift b L (phase (Ideal.Quotient.mk _ s) c)

/-- The output on a pair of representatives agrees with decryption on
the quotient. Thus it does not depend on the chosen representatives. -/
theorem decryptResidue_mk (L : ℕ) (s : R) (c : R × R) :
    decryptResidue b L s (Ideal.Quotient.mk _ c.1, Ideal.Quotient.mk _ c.2) =
      decrypt b L s c := by
  rw [decryptResidue, phase, ← map_mul, ← map_add, basisCenteredLift_mk]
  rfl

/-- Without a size restriction, decryption returns the centered lift. -/
theorem decrypt_fresh_center (red : Reduction R) (hLQ : L ∣ Q) {s e : R} {pk : R × R}
    (hpk : (Q : R) ∣ phase s pk - e) (μ u ξ₀ ξ₁ : R) :
    decrypt b L s (freshCiphertext red L pk μ u ξ₀ ξ₁) =
      basisCenter b L (μ + freshError s e u ξ₀ ξ₁) :=
  basisCenter_eq_of_dvd b (fresh_phase red hLQ hpk μ u ξ₀ ξ₁)

end Center

variable [Fintype ι] (b : Basis ι ℤ R)

/-- For odd L the strict supremum-norm bound is both necessary and
sufficient for the unwrapped value to equal the decryption output. -/
theorem decrypt_fresh_iff (red : Reduction R) (hL : Odd L) (hLQ : L ∣ Q) {s e : R} {pk : R × R}
    (hpk : (Q : R) ∣ phase s pk - e) (μ u ξ₀ ξ₁ : R) :
    decrypt b L s (freshCiphertext red L pk μ u ξ₀ ξ₁) = μ + freshError s e u ξ₀ ξ₁ ↔
      ‖b.equivFun (μ + freshError s e u ξ₀ ξ₁)‖ < (L : ℝ) / 2 :=
  basisCenter_eq_iff_norm_lt b hL (fresh_phase red hLQ hpk μ u ξ₀ ξ₁)

/-- For the explicit public key and encryption formulas the only size
condition is the centered interval for the message plus its discrepancy. -/
theorem decrypt_fresh (red : Reduction R) (hL : Odd L) (hLQ : L ∣ Q)
    (s a e μ u ξ₀ ξ₁ : R)
    (hbound : ‖b.equivFun (μ + (e * u + ξ₀ + ξ₁ * s))‖ < (L : ℝ) / 2) :
    decrypt b L s (freshCiphertext red L (publicKey red Q s a e) μ u ξ₀ ξ₁) =
      μ + (e * u + ξ₀ + ξ₁ * s) :=
  (decrypt_fresh_iff b red hL hLQ (publicKey_phase red Q s a e) μ u ξ₀ ξ₁).mpr hbound

end
end RSFBase.HomomorphicEncryption

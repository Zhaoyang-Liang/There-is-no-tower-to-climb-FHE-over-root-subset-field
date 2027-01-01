import Artifact.Support.HomomorphicEncryption.ProductPhase
import Mathlib.Tactic.FieldSimp

/-! # Joint relinearization and rescaling

The key level L' divides Q. There is no divisibility condition linking
the product modulus L, the key level L', and the output modulus n.
-/

namespace RSFBase.HomomorphicEncryption

variable {R K : Type*} [CommRing R] [Field K] {ℓ : ℕ}

/-- The two exact arguments of the final componentwise rounding. -/
def jointInput (φ : R →+* K) (P L L' n : ℕ) (z : R × R × R) (A : R × R) : K × K :=
  ((n : K) * φ z.1 / L + (n : K) * φ A.1 / ((P : K) * L'),
   (n : K) * φ z.2.1 / L + (n : K) * φ A.2 / ((P : K) * L'))

theorem phase_jointInput (φ : R →+* K) (P L L' n : ℕ) (s : R)
    (z : R × R × R) (A : R × R) :
    phase (φ s) (jointInput φ P L L' n z A) =
      (n : K) / L * φ (phase s (z.1, z.2.1)) +
      (n : K) / ((P : K) * L') * φ (phase s A) := by
  simp only [jointInput, phase, map_add, map_mul, div_eq_mul_inv]
  ring

/-- Before centering at L', round the third coefficient at the new key level. -/
def jointTarget (φ : R →+* K) (round : K → R) (L L' : ℕ) (z : R × R × R) : R :=
  round ((L' : K) * φ z.2.2 / L)

/-- Use one final rounding for each of the two combined components. -/
def relinRescale (red : Reduction R) (φ : R →+* K) (round : K → R)
    (P Q G L L' n : ℕ) (s : R) (z : R × R × R) (d a e : Fin ℓ → R) : R × R :=
  roundPair red round n (jointInput φ P L L' n z (squareAccumulator red P Q G L' s d a e))

variable [CharZero K]

/-- Expand the rounded square coefficient into its exact value and rounding error. -/
theorem jointTarget_identity (φ : R →+* K) (round : K → R) (P L L' n : ℕ)
    (hP : 0 < P) (hL : 0 < L) (hL' : 0 < L') (s : R) (z : R × R × R) (X : R) :
    (n : K) / L * φ (phase s (z.1, z.2.1)) +
      (n : K) / ((P : K) * L') *
        ((P : K) * φ (jointTarget φ round L L' z * s ^ 2) + φ X) =
    (n : K) / L * φ (productPhase s z) +
      (n : K) / L' * roundError φ round ((L' : K) * φ z.2.2 / L) * φ s ^ 2 +
      (n : K) / ((P : K) * L') * φ X := by
  have hp : (P : K) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hl : (L : K) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hl' : (L' : K) ≠ 0 := Nat.cast_ne_zero.mpr hL'.ne'
  simp only [phase, jointTarget, productPhase, roundError, map_mul, map_add, map_pow]
  field_simp
  ring

/-- The joint output has all three contributions, from the square-coefficient
rounding, the digit-weighted errors and the final two component roundings. -/
theorem relinRescale_phase (red : Reduction R) (φ : R →+* K) (round : K → R)
    (P Q G L L' n : ℕ) (hP : 0 < P) (hL : 0 < L) (hL' : 0 < L') (hL'Q : L' ∣ Q)
    (s : R) (z : R × R × R) (d a e : Fin ℓ → R)
    (hd : (∑ j, (G : R) ^ j.val * d j) = red L' (jointTarget φ round L L' z)) :
    Congr φ n (φ (phase s (relinRescale red φ round P Q G L L' n s z d a e)))
      ((n : K) / L * φ (productPhase s z) +
        (n : K) / L' * roundError φ round ((L' : K) * φ z.2.2 / L) * φ s ^ 2 +
        (n : K) / ((P : K) * L') * φ (∑ j, d j * e j) +
        pairError φ round s (jointInput φ P L L' n z (squareAccumulator red P Q G L' s d a e))) := by
  have h := (squareAccumulator_phase red φ P Q G L' hL'Q s
    (jointTarget φ round L L' z) d a e hd).scale (Nat.mul_pos hP hL') n
  rw [Nat.cast_mul] at h
  unfold relinRescale
  refine (roundPair_phase red φ round n s _).trans ?_
  rw [phase_jointInput, ← jointTarget_identity φ round P L L' n hP hL hL' s z]
  exact (h.add_left _).add_right _

end RSFBase.HomomorphicEncryption

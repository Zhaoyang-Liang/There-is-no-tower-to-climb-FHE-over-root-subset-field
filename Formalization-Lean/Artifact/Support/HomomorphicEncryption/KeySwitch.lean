import Artifact.Support.HomomorphicEncryption.Accumulator

/-! # Key switching and rescaling -/

namespace RSFBase.HomomorphicEncryption

variable {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] {ℓ : ℕ}

/-- Divide both integral components by the same modulus in the ambient field. -/
def pairDiv (φ : R →+* K) (p : ℕ) (c : R × R) : K × K := (φ c.1 / p, φ c.2 / p)

theorem phase_pairDiv (φ : R →+* K) (p : ℕ) (s : R) (c : R × R) :
    phase (φ s) (pairDiv φ p c) = φ (phase s c) / p := by
  simp only [phase, pairDiv, map_add, map_mul, div_eq_mul_inv]
  ring

/-- Divide the raw accumulator by P and round componentwise modulo L. -/
def keySwitch (red : Reduction R) (φ : R →+* K) (round : K → R)
    (P Q G L : ℕ) (s : R) (F : ι → R) (d a e : ι → Fin ℓ → R) : R × R :=
  roundPair red round L (pairDiv φ P (accumulator red P Q G L s F d a e))

/-- The error term of switching with accumulator A and digit-weighted error X. -/
def switchError (φ : R →+* K) (round : K → R) (P : ℕ) (s : R) (A : R × R) (X : R) : K :=
  φ X / P + pairError φ round s (pairDiv φ P A)

/-- Center each input component before division, then round at the smaller modulus. -/
def rescale (red : Reduction R) (φ : R →+* K) (round : K → R) (L p : ℕ)
    (c : R × R) : R × R :=
  roundPair red round (L / p) (pairDiv φ p (reducePair red L c))

variable [CharZero K]

theorem keySwitch_phase (red : Reduction R) (φ : R →+* K) (round : K → R)
    (P Q G L : ℕ) (hP : 0 < P) (hLQ : L ∣ Q) (s : R) (F H : ι → R)
    (d a e : ι → Fin ℓ → R)
    (hd : ∀ i, (∑ j, (G : R) ^ j.val * d i j) = red L (H i)) :
    Congr φ L (φ (phase s (keySwitch red φ round P Q G L s F d a e)))
      (φ (target H F) +
        switchError φ round P s (accumulator red P Q G L s F d a e) (digitError d e)) := by
  have h := (accumulator_phase red φ P Q G L hLQ s F H d a e hd).div_left hP
  rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hP.ne')] at h
  unfold keySwitch switchError
  refine (roundPair_phase red φ round L s _).trans ?_
  rw [phase_pairDiv, ← add_assoc]
  exact h.add_right _

/-- Rescaling is valid for any representative of the phase modulo L. -/
theorem rescale_phase_congr (red : Reduction R) (φ : R →+* K) (round : K → R)
    (L p : ℕ) (hp : 0 < p) (hpL : p ∣ L) (s : R) (c : R × R)
    (y : K) (hy : Congr φ L (φ (phase s c)) y) :
    Congr φ (L / p) (φ (phase s (rescale red φ round L p c)))
      (y / p + pairError φ round s (pairDiv φ p (reducePair red L c))) := by
  have h : Congr φ (p * (L / p)) (φ (phase s (reducePair red L c))) y := by
    rw [Nat.mul_div_cancel' hpL]
    exact (Congr.of_dvd_sub φ (phase_reducePair red L s c)).trans hy
  unfold rescale
  refine (roundPair_phase red φ round _ s _).trans ?_
  rw [phase_pairDiv]
  exact (h.div_left hp).add_right _

/-- In particular, a phase lift y in the coefficient ring rescales to y/p + r. -/
theorem rescale_phase (red : Reduction R) (φ : R →+* K) (round : K → R)
    (L p : ℕ) (hp : 0 < p) (hpL : p ∣ L) (s : R) (c : R × R)
    (y : R) (hy : (L : R) ∣ phase s c - y) :
    Congr φ (L / p) (φ (phase s (rescale red φ round L p c)))
      (φ y / p + pairError φ round s (pairDiv φ p (reducePair red L c))) :=
  rescale_phase_congr red φ round L p hp hpL s c (φ y) (Congr.of_dvd_sub φ hy)

end RSFBase.HomomorphicEncryption

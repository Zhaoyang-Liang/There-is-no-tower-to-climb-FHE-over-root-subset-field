import Artifact.Support.HomomorphicEncryption.KeySwitch

/-! # Products, deferred sums and ordinary relinearization -/

namespace RSFBase.HomomorphicEncryption

variable {R K ι : Type*} [CommRing R] [Field K] {ℓ : ℕ}

/-- The phase of a triple before relinearization. -/
def productPhase (s : R) (z : R × R × R) : R := z.1 + z.2.1 * s + z.2.2 * s ^ 2

/-- Multiplication forms the three coefficients and reduces each modulo L. -/
def multiply (red : Reduction R) (L : ℕ) (c c' : R × R) : R × R × R :=
  (red L (c.1 * c'.1), red L (c.1 * c'.2 + c.2 * c'.1), red L (c.2 * c'.2))

theorem multiply_phase (red : Reduction R) (L : ℕ) (s : R) (c c' : R × R) :
    (L : R) ∣ productPhase s (multiply red L c c') - phase s c * phase s c' := by
  rw [← residue_eq_iff]
  simp only [productPhase, phase, multiply, map_add, map_mul, map_pow, red.residue (dvd_refl L)]
  ring

/-- Triples can be added before applying the switch for the square term. -/
theorem productPhase_sum (s : R) (t : Finset ι) (z : ι → R × R × R) :
    productPhase s (∑ i ∈ t, z i) = ∑ i ∈ t, productPhase s (z i) := by
  simp only [productPhase, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, Finset.sum_add_distrib]

theorem sum_multiply_phase (red : Reduction R) (L : ℕ) (s : R) (t : Finset ι)
    (c c' : ι → R × R) :
    (L : R) ∣ productPhase s (∑ i ∈ t, multiply red L (c i) (c' i)) -
      ∑ i ∈ t, phase s (c i) * phase s (c' i) := by
  rw [productPhase_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun _ _ => multiply_phase red L s _ _

/-- Only the square target is needed for relinearization. -/
def squareAccumulator (red : Reduction R) (P Q G L : ℕ) (s : R) (d a e : Fin ℓ → R) : R × R :=
  accumulator red P Q G L s (fun _ : Unit => s ^ 2) (fun _ => d) (fun _ => a) (fun _ => e)

theorem squareAccumulator_phase (red : Reduction R) (φ : R →+* K) (P Q G L : ℕ) (hLQ : L ∣ Q)
    (s H : R) (d a e : Fin ℓ → R) (hd : (∑ j, (G : R) ^ j.val * d j) = red L H) :
    Congr φ (P * L) (φ (phase s (squareAccumulator red P Q G L s d a e)))
      ((P : K) * φ (H * s ^ 2) + φ (∑ j, d j * e j)) := by
  simpa only [squareAccumulator, target, digitError, Fintype.sum_unique] using
    accumulator_phase red φ P Q G L hLQ s (fun _ : Unit => s ^ 2) (fun _ => H)
      (fun _ => d) (fun _ => a) (fun _ => e) (fun _ => hd)

/-- Add the first two components to the result of switching the square term. -/
def relinearize (red : Reduction R) (φ : R →+* K) (round : K → R)
    (P Q G L : ℕ) (s : R) (z : R × R × R) (d a e : Fin ℓ → R) : R × R :=
  reducePair red L ((z.1, z.2.1) + keySwitch red φ round P Q G L s
    (fun _ : Unit => s ^ 2) (fun _ => d) (fun _ => a) (fun _ => e))

variable [CharZero K]

/-- The output phase is the triple's phase plus the ordinary switch error. -/
theorem relinearize_phase (red : Reduction R) (φ : R →+* K) (round : K → R)
    (P Q G L : ℕ) (hP : 0 < P) (hLQ : L ∣ Q) (s : R) (z : R × R × R)
    (d a e : Fin ℓ → R) (hd : (∑ j, (G : R) ^ j.val * d j) = red L z.2.2) :
    Congr φ L (φ (phase s (relinearize red φ round P Q G L s z d a e)))
      (φ (productPhase s z) + switchError φ round P s
        (squareAccumulator red P Q G L s d a e) (∑ j, d j * e j)) := by
  have h := keySwitch_phase red φ round P Q G L hP hLQ s (fun _ : Unit => s ^ 2)
    (fun _ => z.2.2) (fun _ => d) (fun _ => a) (fun _ => e) (fun _ => hd)
  simp only [target, digitError, Fintype.sum_unique] at h
  unfold relinearize
  refine (Congr.of_dvd_sub φ (phase_reducePair red L s _)).trans ?_
  rw [phase_add, map_add, productPhase, map_add, add_assoc]
  exact h.add_left _

/-- Applying a single switch after a finite sum adds a single switch error. -/
theorem relinearize_sum_multiply_phase (red : Reduction R) (φ : R →+* K) (round : K → R)
    (P Q G L : ℕ) (hP : 0 < P) (hLQ : L ∣ Q) (s : R) (t : Finset ι) (c c' : ι → R × R)
    (d a e : Fin ℓ → R)
    (hd : (∑ j, (G : R) ^ j.val * d j) =
      red L (∑ i ∈ t, multiply red L (c i) (c' i)).2.2) :
    Congr φ L
      (φ (phase s (relinearize red φ round P Q G L s
        (∑ i ∈ t, multiply red L (c i) (c' i)) d a e)))
      (φ (∑ i ∈ t, phase s (c i) * phase s (c' i)) +
        switchError φ round P s (squareAccumulator red P Q G L s d a e) (∑ j, d j * e j)) := by
  exact (relinearize_phase red φ round P Q G L hP hLQ s _ d a e hd).trans
    ((Congr.of_dvd_sub φ (sum_multiply_phase red L s t c c')).add_right _)

end RSFBase.HomomorphicEncryption

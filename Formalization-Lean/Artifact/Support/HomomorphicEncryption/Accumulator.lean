import Artifact.Support.HomomorphicEncryption.PhaseArithmetic

/-! # From evaluation rows to the accumulator phase -/

namespace RSFBase.HomomorphicEncryption

variable {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] {ℓ : ℕ}

/-- A public row at the original key modulus P·Q. -/
def evalRow (red : Reduction R) (P Q G j : ℕ) (s F a e : R) : R × R :=
  reducePair red (P * Q) ((P : R) * (G : R) ^ j * F - a * s + e, a)

/-- The weighted sum of row pairs before the final reduction. -/
def weightedRows (d : ι → Fin ℓ → R) (E : ι → Fin ℓ → R × R) : R × R :=
  (∑ i, ∑ j, d i j * (E i j).1, ∑ i, ∑ j, d i j * (E i j).2)

/-- Raw accumulation first reduces the public rows to P·L. -/
def accumulator (red : Reduction R) (P Q G L : ℕ) (s : R) (F : ι → R)
    (d a e : ι → Fin ℓ → R) : R × R :=
  reducePair red (P * L) (weightedRows d fun i j =>
    reducePair red (P * L) (evalRow red P Q G j.val s (F i) (a i j) (e i j)))

def target (H F : ι → R) : R := ∑ i, H i * F i

def digitError (d e : ι → Fin ℓ → R) : R := ∑ i, ∑ j, d i j * e i j

theorem phase_weightedRows (s : R) (d : ι → Fin ℓ → R) (E : ι → Fin ℓ → R × R) :
    phase s (weightedRows d E) = ∑ i, ∑ j, d i j * phase s (E i j) := by
  simp only [phase, weightedRows, Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc]

/-- The two public components cancel their common a·s term even after
reduction from P·Q to P·L. -/
theorem evalRow_phase (red : Reduction R) (P Q G L j : ℕ) (hLQ : L ∣ Q) (s F a e : R) :
    ((P * L : ℕ) : R) ∣
      phase s (reducePair red (P * L) (evalRow red P Q G j s F a e)) -
        ((P : R) * (G : R) ^ j * F + e) := by
  rw [← residue_eq_iff]
  simp only [phase, reducePair, evalRow, map_add, map_mul, map_sub,
    red.residue (dvd_refl (P * L)), red.residue (Nat.mul_dvd_mul_left P hLQ)]
  ring

/-- Collect the target and error terms before reducing the sum. -/
theorem sum_digit_contributions (P G : ℕ) (F H : ι → R) (d e : ι → Fin ℓ → R)
    (hd : ∀ i, (∑ j, (G : R) ^ j.val * d i j) = H i) :
    (∑ i, ∑ j, d i j * ((P : R) * (G : R) ^ j.val * F i + e i j)) =
      (P : R) * target H F + digitError d e := by
  simp only [mul_add, Finset.sum_add_distrib, target, digitError]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hd i, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The accumulator identity for exact integral digit expansions, derived
from the two components of each evaluation row. -/
theorem accumulator_dvd_sub (red : Reduction R) (P Q G L : ℕ) (hLQ : L ∣ Q)
    (s : R) (F H : ι → R) (d a e : ι → Fin ℓ → R)
    (hd : ∀ i, (∑ j, (G : R) ^ j.val * d i j) = H i) :
    ((P * L : ℕ) : R) ∣ phase s (accumulator red P Q G L s F d a e) -
      ((P : R) * target H F + digitError d e) := by
  rw [← residue_eq_iff, accumulator]
  refine ((residue_eq_iff _ _ _).mpr (phase_reducePair red _ _ _)).trans ?_
  rw [phase_weightedRows, ← sum_digit_contributions P G F H d e hd, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul]
  exact congrArg (_ * ·) ((residue_eq_iff _ _ _).mpr
    (evalRow_phase red P Q G L j.val hLQ s (F i) (a i j) (e i j)))

/-- A centered lift and the original target coefficients agree modulo L. -/
theorem target_reduce_dvd_sub (red : Reduction R) (L : ℕ) (H F : ι → R) :
    (L : R) ∣ target (red L ∘ H) F - target H F := by
  rw [← residue_eq_iff]
  simp only [target, Function.comp_apply, map_sum, map_mul, red.residue (dvd_refl L)]

/-- The phase formula in the ambient field for the exact centered lift. -/
theorem accumulator_phase_centered (red : Reduction R) (φ : R →+* K)
    (P Q G L : ℕ) (hLQ : L ∣ Q) (s : R) (F H : ι → R) (d a e : ι → Fin ℓ → R)
    (hd : ∀ i, (∑ j, (G : R) ^ j.val * d i j) = red L (H i)) :
    Congr φ (P * L) (φ (phase s (accumulator red P Q G L s F d a e)))
      ((P : K) * φ (target (red L ∘ H) F) + φ (digitError d e)) := by
  have h := Congr.of_dvd_sub φ
    (accumulator_dvd_sub red P Q G L hLQ s F (red L ∘ H) d a e hd)
  rwa [map_add, map_mul, map_natCast] at h

/-- The centered target can be replaced by any representative in the same
classes. The factor P transports the congruence from L to P·L. -/
theorem accumulator_phase (red : Reduction R) (φ : R →+* K)
    (P Q G L : ℕ) (hLQ : L ∣ Q) (s : R) (F H : ι → R) (d a e : ι → Fin ℓ → R)
    (hd : ∀ i, (∑ j, (G : R) ^ j.val * d i j) = red L (H i)) :
    Congr φ (P * L) (φ (phase s (accumulator red P Q G L s F d a e)))
      ((P : K) * φ (target H F) + φ (digitError d e)) := by
  refine (accumulator_phase_centered red φ P Q G L hLQ s F H d a e hd).trans ?_
  obtain ⟨u, hu⟩ := target_reduce_dvd_sub red L H F
  refine ⟨u, ?_⟩
  rw [add_sub_add_right_eq_sub, ← mul_sub, ← map_sub, hu, map_mul, map_natCast,
    Nat.cast_mul, mul_assoc]

end RSFBase.HomomorphicEncryption

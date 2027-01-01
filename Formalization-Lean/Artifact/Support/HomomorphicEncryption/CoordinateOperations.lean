import Artifact.Support.HomomorphicEncryption.BalancedPhase
import Artifact.Support.HomomorphicEncryption.BasisRound
import Artifact.Support.HomomorphicEncryption.ProjectedRounding

/-! # Coordinate formulas for the arithmetic operations

The field-valued arguments and the formulas computed directly in
integral coordinates give the identical output pair, including ties.
-/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R K κ ι : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] [Finite κ]
  (b : Basis κ ℤ R) {ℓ : ℕ}

theorem basisRound_eq_projectRow (m n : ℕ) (x : R) :
    basisRound b ((m : K) * algebraMap R K x / n) = projectRow b m n x := by
  apply b.ext_elem
  intro i
  rw [repr_basisRound, basisCoordinate_scale, basisCoordinate_algebraMap, repr_projectRow]

theorem basisRound_div (n : ℕ) (x : R) :
    basisRound b (algebraMap R K x / n) = projectRow b 1 n x := by
  simpa only [Nat.cast_one, one_mul] using basisRound_eq_projectRow (K := K) b 1 n x

/-- The concrete integral pair used for switching and rescaling. -/
def divideAndRound (n p : ℕ) (c : R × R) : R × R :=
  (basisCenter b n (projectRow b 1 p c.1), basisCenter b n (projectRow b 1 p c.2))

theorem roundPair_pairDiv (n p : ℕ) (c : R × R) :
    roundPair (basisReduction b) (basisRound b) n (pairDiv (algebraMap R K) p c) =
      divideAndRound b n p c := by
  simp only [roundPair, reducePair, pairDiv, basisReduction_apply, basisRound_div,
    divideAndRound]

theorem keySwitch_eq_divideAndRound [Fintype ι] (P Q G L : ℕ) (s : R)
    (F : ι → R) (d a e : ι → Fin ℓ → R) :
    keySwitch (basisReduction b) (algebraMap R K) (basisRound b) P Q G L s F d a e =
      divideAndRound b L P (accumulator (basisReduction b) P Q G L s F d a e) :=
  roundPair_pairDiv (K := K) b L P _

theorem rescale_eq_divideAndRound (L p : ℕ) (c : R × R) :
    rescale (basisReduction b) (algebraMap R K) (basisRound b) L p c =
      divideAndRound b (L / p) p (reducePair (basisReduction b) L c) :=
  roundPair_pairDiv (K := K) b (L / p) p _

theorem relinearize_eq_divideAndRound (P Q G L : ℕ) (s : R)
    (z : R × R × R) (d a e : Fin ℓ → R) :
    relinearize (basisReduction b) (algebraMap R K) (basisRound b) P Q G L s z d a e =
      reducePair (basisReduction b) L ((z.1, z.2.1) +
        divideAndRound b L P (squareAccumulator (basisReduction b) P Q G L s d a e)) := by
  rw [relinearize, keySwitch_eq_divideAndRound]
  rfl

theorem jointTarget_eq_projectRow (L L' : ℕ) (z : R × R × R) :
    jointTarget (algebraMap R K) (basisRound b) L L' z = projectRow b L' L z.2.2 :=
  basisRound_eq_projectRow (K := K) b L' L z.2.2

theorem basisRound_joint (n L D : ℕ) (z A : R) :
    basisCenter b n (basisRound b ((n : K) * algebraMap R K z / L +
      (n : K) * algebraMap R K A / D)) = jointRounded b n L D z A := by
  apply b.ext_elem
  intro i
  rw [repr_basisCenter, repr_basisRound, basisCoordinate_add, basisCoordinate_scale,
    basisCoordinate_scale, basisCoordinate_algebraMap, basisCoordinate_algebraMap,
    repr_jointRounded, jointArg]

/-- Identify the joint output with the two coordinatewise rounded expressions. -/
theorem relinRescale_eq_jointRounded (P Q G L L' n : ℕ) (s : R)
    (z : R × R × R) (d a e : Fin ℓ → R) :
    let A := squareAccumulator (basisReduction b) P Q G L' s d a e
    relinRescale (basisReduction b) (algebraMap R K) (basisRound b) P Q G L L' n s z d a e =
      (jointRounded b n L (P * L') z.1 A.1, jointRounded b n L (P * L') z.2.1 A.2) := by
  simp only [relinRescale, roundPair, reducePair, jointInput, basisReduction_apply,
    ← Nat.cast_mul, basisRound_joint]

/-- The joint phase identity directly for the integral coordinate algorithm,
including the prescribed digit count and restriction of the public rows. -/
theorem jointRounded_phase_balanced (P Q G L L' n : ℕ) (hP : 0 < P) (hQ : Odd Q)
    (hG : Odd G) (hG3 : 3 ≤ G) (hL : 0 < L) (hL'Q : L' ∣ Q)
    (s : R) (z : R × R × R) (a e : Fin (Nat.clog G Q) → R) :
    let φ := algebraMap R K
    let d := digitVector b G L' (projectRow b L' L z.2.2)
    let a' := levelRows G hQ hL'Q a
    let e' := levelRows G hQ hL'Q e
    let A := squareAccumulator (basisReduction b) P Q G L' s d a' e'
    Congr φ n
      (φ (phase s (jointRounded b n L (P * L') z.1 A.1, jointRounded b n L (P * L') z.2.1 A.2)))
      ((n : K) / L * φ (productPhase s z) +
        (n : K) / L' * roundError φ (basisRound b) ((L' : K) * φ z.2.2 / L) * φ s ^ 2 +
        (n : K) / ((P : K) * L') * φ (∑ j, d j * e' j) +
        pairError φ (basisRound b) s (jointInput φ P L L' n z A)) := by
  have h := relinRescale_phase_balanced b (algebraMap R K) (basisRound b)
    P Q G L L' n hP hQ hG hG3 hL hL'Q s z a e
  dsimp only at h
  rw [relinRescale_eq_jointRounded, jointTarget_eq_projectRow] at h
  exact h

end RSFBase.HomomorphicEncryption

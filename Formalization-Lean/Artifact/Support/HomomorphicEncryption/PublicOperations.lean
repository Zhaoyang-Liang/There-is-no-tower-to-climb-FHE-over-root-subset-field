import Artifact.Support.HomomorphicEncryption.CoordinateOperations

/-! # Evaluation on public residue classes

Only key generation uses the secret and the sampled row components.
The accumulator and the switching output below take the published row
classes and the input classes. Consequently their values are independent
of every choice of representatives.
-/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R K ι κ : Type*} [CommRing R] [Fintype ι] [Finite κ]

/-- A family of public row pairs modulo P·Q, indexed by target and digit. -/
abbrev PublicRows (R ι : Type*) [CommRing R] (P Q G : ℕ) :=
  ι → Fin (Nat.clog G Q) →
    (R ⧸ Ideal.span {((P * Q : ℕ) : R)}) × (R ⧸ Ideal.span {((P * Q : ℕ) : R)})

/-- Publish the two residues of each row at the full key modulus. -/
def evaluationRows (P Q G : ℕ) (s : R) (F : ι → R)
    (a e : ι → Fin (Nat.clog G Q) → R) : PublicRows R ι P Q G :=
  fun i j =>
    (Ideal.Quotient.mk _ ((P : R) * (G : R) ^ j.val * F i - a i j * s + e i j),
      Ideal.Quotient.mk _ (a i j))

variable (b : Basis κ ℤ R)

/-- Compute the centered accumulator from public residue classes alone. -/
def publicAccumulator (P Q G L : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q)
    (H : ι → R ⧸ Ideal.span {(L : R)}) (E : PublicRows R ι P Q G) : R × R :=
  let red := basisReduction b
  reducePair red (P * L) (weightedRows
    (fun i (j : Fin (Nat.clog G L)) => basisDigit b G (basisCenteredLift b L (H i)) j.val)
    fun i j =>
      let c := levelRows G hQ hLQ (E i) j
      reducePair red (P * L) (basisCenteredLift b (P * Q) c.1, basisCenteredLift b (P * Q) c.2))

/-- Switch a family of input classes with public keys and integer coordinate arithmetic. -/
def publicKeySwitch (P Q G L : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q)
    (H : ι → R ⧸ Ideal.span {(L : R)}) (E : PublicRows R ι P Q G) : R × R :=
  divideAndRound b L P (publicAccumulator b P Q G L hQ hLQ H E)

/-- Evaluating the published classes gives exactly the accumulator used in
the phase derivation. This equality is in R × R before passing to a quotient. -/
theorem publicAccumulator_mk (P Q G L : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q)
    (s : R) (F H : ι → R) (a e : ι → Fin (Nat.clog G Q) → R) :
    publicAccumulator b P Q G L hQ hLQ (fun i => Ideal.Quotient.mk _ (H i))
      (evaluationRows P Q G s F a e) =
    accumulator (basisReduction b) P Q G L s F (digitVector b G L ∘ H)
      (levelRows G hQ hLQ ∘ a) (levelRows G hQ hLQ ∘ e) := by
  rfl

variable [IsDomain R] [CharZero R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]

/-- Correctness of the public computation with the actual digit count and tie rule. -/
theorem publicKeySwitch_phase (P Q G L : ℕ) (hP : 0 < P) (hQ : Odd Q)
    (hG : Odd G) (hG3 : 3 ≤ G) (hLQ : L ∣ Q) (s : R)
    (F H : ι → R) (a e : ι → Fin (Nat.clog G Q) → R) :
    let φ := algebraMap R K
    let E := evaluationRows P Q G s F a e
    let h := fun i => Ideal.Quotient.mk (Ideal.span {(L : R)}) (H i)
    let d := digitVector b G L ∘ H
    let e' := levelRows G hQ hLQ ∘ e
    Congr φ L (φ (phase s (publicKeySwitch b P Q G L hQ hLQ h E)))
      (φ (target H F) + switchError φ (basisRound b) P s
        (publicAccumulator b P Q G L hQ hLQ h E) (digitError d e')) := by
  dsimp only [publicKeySwitch]
  rw [publicAccumulator_mk, ← keySwitch_eq_divideAndRound (K := K)]
  exact keySwitch_phase_balanced b (algebraMap R K) (basisRound b)
    P Q G L hP hQ hG hG3 hLQ s F H a e

/-- Publish just the square target for the multiplication operations. -/
def squareRows (P Q G : ℕ) (s : R) (a e : Fin (Nat.clog G Q) → R) :
    PublicRows R Unit P Q G :=
  evaluationRows P Q G s (fun _ => s ^ 2) (fun _ => a) (fun _ => e)

/-- The ordinary output needs only the triple and its public square rows. -/
def publicRelinearize (P Q G L : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q)
    (z : R × R × R) (E : PublicRows R Unit P Q G) : R × R :=
  reducePair (basisReduction b) L ((z.1, z.2.1) +
    publicKeySwitch b P Q G L hQ hLQ (fun _ => Ideal.Quotient.mk _ z.2.2) E)

/-- The joint output can be evaluated entirely on integer coordinates. -/
def publicRelinRescale (P Q G L L' n : ℕ) (hQ : Odd Q) (hL'Q : L' ∣ Q)
    (z : R × R × R) (E : PublicRows R Unit P Q G) : R × R :=
  let A := publicAccumulator b P Q G L' hQ hL'Q
    (fun _ => Ideal.Quotient.mk _ (projectRow b L' L z.2.2)) E
  (jointRounded b n L (P * L') z.1 A.1, jointRounded b n L (P * L') z.2.1 A.2)

/-- The public ordinary output realizes the phase proved for the square switch. -/
theorem publicRelinearize_phase (P Q G L : ℕ) (hP : 0 < P) (hQ : Odd Q)
    (hG : Odd G) (hG3 : 3 ≤ G) (hLQ : L ∣ Q) (s : R)
    (z : R × R × R) (a e : Fin (Nat.clog G Q) → R) :
    let φ := algebraMap R K
    let E := squareRows P Q G s a e
    let h := fun _ : Unit => Ideal.Quotient.mk (Ideal.span {(L : R)}) z.2.2
    let d := digitVector b G L z.2.2
    let e' := levelRows G hQ hLQ e
    Congr φ L (φ (phase s (publicRelinearize b P Q G L hQ hLQ z E)))
      (φ (productPhase s z) + switchError φ (basisRound b) P s
        (publicAccumulator b P Q G L hQ hLQ h E) (∑ j, d j * e' j)) := by
  have h := relinearize_phase_balanced b (algebraMap R K) (basisRound b)
    P Q G L hP hQ hG hG3 hLQ s z a e
  dsimp only at h
  rw [relinearize_eq_divideAndRound] at h
  exact h

/-- The public joint output has the prescribed phase, even when L does not divide Q. -/
theorem publicRelinRescale_phase (P Q G L L' n : ℕ) (hP : 0 < P) (hQ : Odd Q)
    (hG : Odd G) (hG3 : 3 ≤ G) (hL : 0 < L) (hL'Q : L' ∣ Q)
    (s : R) (z : R × R × R) (a e : Fin (Nat.clog G Q) → R) :
    let φ := algebraMap R K
    let E := squareRows P Q G s a e
    let X := projectRow b L' L z.2.2
    let d := digitVector b G L' X
    let e' := levelRows G hQ hL'Q e
    let A := publicAccumulator b P Q G L' hQ hL'Q (fun _ => Ideal.Quotient.mk _ X) E
    Congr φ n (φ (phase s (publicRelinRescale b P Q G L L' n hQ hL'Q z E)))
      ((n : K) / L * φ (productPhase s z) +
        (n : K) / L' * roundError φ (basisRound b) ((L' : K) * φ z.2.2 / L) * φ s ^ 2 +
        (n : K) / ((P : K) * L') * φ (∑ j, d j * e' j) +
        pairError φ (basisRound b) s (jointInput φ P L L' n z A)) :=
  jointRounded_phase_balanced (K := K) b P Q G L L' n hP hQ hG hG3 hL hL'Q s z a e

/-- Rescaling takes the centered lifts of the two input residue classes. -/
def publicRescale (L p : ℕ)
    (c : (R ⧸ Ideal.span {(L : R)}) × (R ⧸ Ideal.span {(L : R)})) : R × R :=
  divideAndRound b (L / p) p (basisCenteredLift b L c.1, basisCenteredLift b L c.2)

/-- Public rescaling gives y/p plus component errors for every integral phase lift y. -/
theorem publicRescale_phase (L p : ℕ) (hp : 0 < p) (hpL : p ∣ L)
    (s : R) (c : R × R) (y : R) (hy : (L : R) ∣ phase s c - y) :
    let φ := algebraMap R K
    let C := (Ideal.Quotient.mk (Ideal.span {(L : R)}) c.1,
      Ideal.Quotient.mk (Ideal.span {(L : R)}) c.2)
    Congr φ (L / p) (φ (phase s (publicRescale b L p C)))
      (φ y / p + pairError φ (basisRound b) s (pairDiv φ p (reducePair (basisReduction b) L c))) := by
  have h := rescale_phase (basisReduction b) (algebraMap R K) (basisRound b)
    L p hp hpL s c y hy
  rw [rescale_eq_divideAndRound] at h
  exact h

end RSFBase.HomomorphicEncryption

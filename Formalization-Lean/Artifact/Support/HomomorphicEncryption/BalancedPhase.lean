import Artifact.Support.HomomorphicEncryption.BasisReduction
import Artifact.Support.HomomorphicEncryption.JointPhase

/-! # Output phases with the prescribed balanced digits

The evaluation rows are provided at the full key level Q. At level L
we take the first ⌈log_G L⌉ rows and compute the digits from the chosen
integral basis. No digit reconstruction hypothesis is required.
-/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R K ι κ : Type*} [CommRing R] [Field K] [Fintype ι] [Finite κ]
  (b : Basis κ ℤ R)

/-- Restrict a full family of key rows to the indices needed at a divisor L of Q. -/
def levelRows (G : ℕ) {Q L : ℕ} (hQ : Odd Q) (hLQ : L ∣ Q)
    (a : Fin (Nat.clog G Q) → R) : Fin (Nat.clog G L) → R :=
  a ∘ Fin.castLE (Nat.clog_mono_right G (Nat.le_of_dvd hQ.pos hLQ))

/-- The balanced radix digits of the centered representative of a class. -/
def digitVector (G L : ℕ) (x : R) (j : Fin (Nat.clog G L)) : R :=
  basisDigit b G (basisReduction b L x) j.val

/-- The chosen representative of x modulo L does not affect the digits. -/
theorem digitVector_eq_of_dvd (G L : ℕ) {x y : R} (h : (L : R) ∣ x - y) :
    digitVector b G L x = digitVector b G L y := by
  funext j
  simp only [digitVector, basisReduction_apply, basisCenter_eq_of_dvd b h]

theorem accumulator_phase_balanced (φ : R →+* K)
    (P Q G L : ℕ) (hQ : Odd Q) (hG : Odd G) (hG3 : 3 ≤ G) (hLQ : L ∣ Q)
    (s : R) (F H : ι → R) (a e : ι → Fin (Nat.clog G Q) → R) :
    let red := basisReduction b
    let d := digitVector b G L ∘ H
    let a' := levelRows G hQ hLQ ∘ a
    let e' := levelRows G hQ hLQ ∘ e
    Congr φ (P * L) (φ (phase s (accumulator red P Q G L s F d a' e')))
      ((P : K) * φ (target (red L ∘ H) F) + φ (digitError d e')) :=
  accumulator_phase_centered _ φ P Q G L hLQ s F H _ _ _ fun i =>
    basisReduction_digit_sum b (hQ.of_dvd_nat hLQ) hG hG3 (H i)

variable [CharZero K]

theorem keySwitch_phase_balanced (φ : R →+* K) (round : K → R)
    (P Q G L : ℕ) (hP : 0 < P) (hQ : Odd Q) (hG : Odd G) (hG3 : 3 ≤ G) (hLQ : L ∣ Q)
    (s : R) (F H : ι → R) (a e : ι → Fin (Nat.clog G Q) → R) :
    let red := basisReduction b
    let d := digitVector b G L ∘ H
    let a' := levelRows G hQ hLQ ∘ a
    let e' := levelRows G hQ hLQ ∘ e
    Congr φ L (φ (phase s (keySwitch red φ round P Q G L s F d a' e')))
      (φ (target H F) +
        switchError φ round P s (accumulator red P Q G L s F d a' e') (digitError d e')) :=
  keySwitch_phase _ φ round P Q G L hP hLQ s F H _ _ _ fun i =>
    basisReduction_digit_sum b (hQ.of_dvd_nat hLQ) hG hG3 (H i)

/-- The standard centered decryption is itself an admissible phase lift. -/
theorem rescale_phase_centered (φ : R →+* K) (round : K → R)
    (L p : ℕ) (hp : 0 < p) (hpL : p ∣ L) (s : R) (c : R × R) :
    let red := basisReduction b
    Congr φ (L / p) (φ (phase s (rescale red φ round L p c)))
      (φ (red L (phase s c)) / p + pairError φ round s (pairDiv φ p (reducePair red L c))) :=
  rescale_phase _ φ round L p hp hpL s c _ (dvd_sub_comm.mpr ((basisReduction b).dvd_sub L _))

theorem relinearize_phase_balanced (φ : R →+* K) (round : K → R)
    (P Q G L : ℕ) (hP : 0 < P) (hQ : Odd Q) (hG : Odd G) (hG3 : 3 ≤ G) (hLQ : L ∣ Q)
    (s : R) (z : R × R × R) (a e : Fin (Nat.clog G Q) → R) :
    let red := basisReduction b
    let d := digitVector b G L z.2.2
    let a' := levelRows G hQ hLQ a
    let e' := levelRows G hQ hLQ e
    Congr φ L (φ (phase s (relinearize red φ round P Q G L s z d a' e')))
      (φ (productPhase s z) + switchError φ round P s
        (squareAccumulator red P Q G L s d a' e') (∑ j, d j * e' j)) :=
  relinearize_phase _ φ round P Q G L hP hLQ s z _ _ _
    (basisReduction_digit_sum b (hQ.of_dvd_nat hLQ) hG hG3 z.2.2)

theorem relinRescale_phase_balanced (φ : R →+* K) (round : K → R)
    (P Q G L L' n : ℕ) (hP : 0 < P) (hQ : Odd Q) (hG : Odd G) (hG3 : 3 ≤ G)
    (hL : 0 < L) (hL'Q : L' ∣ Q)
    (s : R) (z : R × R × R) (a e : Fin (Nat.clog G Q) → R) :
    let red := basisReduction b
    let d := digitVector b G L' (jointTarget φ round L L' z)
    let a' := levelRows G hQ hL'Q a
    let e' := levelRows G hQ hL'Q e
    Congr φ n (φ (phase s (relinRescale red φ round P Q G L L' n s z d a' e')))
      ((n : K) / L * φ (productPhase s z) +
        (n : K) / L' * roundError φ round ((L' : K) * φ z.2.2 / L) * φ s ^ 2 +
        (n : K) / ((P : K) * L') * φ (∑ j, d j * e' j) +
        pairError φ round s (jointInput φ P L L' n z (squareAccumulator red P Q G L' s d a' e'))) :=
  relinRescale_phase _ φ round P Q G L L' n hP hL (hQ.of_dvd_nat hL'Q).pos hL'Q s z _ _ _
    (basisReduction_digit_sum b (hQ.of_dvd_nat hL'Q) hG hG3 (jointTarget φ round L L' z))

end RSFBase.HomomorphicEncryption

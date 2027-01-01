import Artifact.Support.HomomorphicEncryption.ProductRounding

/-! # Exact lifts and normalized identities for the public product procedures -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {K : Type*} [Field K] [CharZero K] {P Q L L' n p : ℕ}

/-- Evaluation of the joint formula at an arbitrary positive output modulus.
The new modulus need not divide or be bounded by the old one. -/
theorem eval_product_joint (hP : 0 < P) (hL : 0 < L) (hL' : 0 < L') (hn : 0 < n)
    (f : K →+* ℂ) (Δ : ℝ) (hΔ : 0 < Δ) (Y s X ec r y : K)
    (hy : y = (n : K) / L * Y + (n : K) / L' * ec * s ^ 2 +
      (n : K) / ((P : K) * L') * X + r) :
    f y / ((n : ℂ) * Δ / L) - f Y / Δ =
      (L : ℂ) / ((L' : ℂ) * Δ) * (f ec * f s ^ 2 + f X / P) +
      (L : ℂ) / ((n : ℂ) * Δ) * f r := by
  have hP' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hL₀ : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hL₁ : (L' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL'.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hΔ' : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  simp only [hy, map_add, map_div₀, map_mul, map_pow, map_natCast]
  field_simp
  ring

variable {R κ : Type*} [CommRing R] [Finite κ] (b : Basis κ ℤ R)

/-- Weighted sum of the actual level rows, using the digits of the centered input. -/
def squareDigitSum (Q G L : ℕ) (hQ : Odd Q) (hLQ : L ∣ Q) (x : R)
    (e : Fin (Nat.clog G Q) → R) : R :=
  ∑ j, digitVector b G L x j * levelRows G hQ hLQ e j

variable [IsDomain R] [CharZero R] [Algebra R K] [IsFractionRing R K]

/-- The signed normalized difference for the joint procedure, with the projection
and the final rounding evaluated on the actual inputs. -/
theorem publicProduct_joint_lift (P Q G L L' n : ℕ) (hP : 0 < P) (hQ : Odd Q)
    (hG : Odd G) (hG3 : 3 ≤ G) (hL : 0 < L) (hL'Q : L' ∣ Q) (hn : 0 < n)
    (s : R) (z : R × R × R) (a e : Fin (Nat.clog G Q) → R) :
    let φ := algebraMap R K
    let E := squareRows P Q G s a e
    let c := projectRow b L' L z.2.2
    let X := squareDigitSum b Q G L' hQ hL'Q c e
    let A := publicSquareAccumulator b P Q G L' hQ hL'Q c E
    let C := publicRelinRescale b P Q G L L' n hQ hL'Q z E
    let ec := φ c - (L' : K) * φ z.2.2 / L
    let r := pairError φ (basisRound b) s (jointInput φ P L L' n z A)
    let Y := productPhase s z
    ∃ y : R, (n : R) ∣ phase s C - y ∧
      φ y = (n : K) / L * φ Y + (n : K) / L' * ec * φ s ^ 2 +
        (n : K) / ((P : K) * L') * φ X + r ∧
      (basisCenter b n y = y → decrypt b n s C = y) ∧
      ∀ (f : K →+* ℂ) (Δ : ℝ), 0 < Δ →
        f (φ y) / ((n : ℂ) * Δ / L) - f (φ Y) / Δ =
          (L : ℂ) / ((L' : ℂ) * Δ) * (f ec * f (φ s) ^ 2 + f (φ X) / P) +
          (L : ℂ) / ((n : ℂ) * Δ) * f r := by
  intro φ E c X A C ec r Y
  obtain ⟨y, hy, he⟩ := (publicRelinRescale_phase (K := K) b P Q G L L' n
    hP hQ hG hG3 hL hL'Q s z a e).exists_lift
  rw [roundError, basisRound_eq_projectRow] at he
  exact ⟨y, hy, he, fun hc => (basisCenter_eq_of_dvd b hy).trans hc,
    fun f Δ hΔ => eval_product_joint hP hL (hQ.of_dvd_nat hL'Q).pos hn f Δ hΔ
      (φ Y) (φ s) (φ X) ec r (φ y) he⟩

/-- The projected coefficient and digit sum coincide with the unprojected ones
at the same key level. The lift works for both public outputs. -/
theorem publicProduct_separate_lift (P Q G L p : ℕ) (hP : Odd P) (hQ : Odd Q)
    (hG : Odd G) (hG3 : 3 ≤ G) (hLQ : L ∣ Q) (hpL : p ∣ L)
    (s : R) (z : R × R × R) (a e : Fin (Nat.clog G Q) → R) :
    let φ := algebraMap R K
    let E := squareRows P Q G s a e
    let D := (z.1, z.2.1)
    let X := squareDigitSum b Q G L hQ hLQ z.2.2 e
    let A := publicSquareAccumulator b P Q G L hQ hLQ z.2.2 E
    let C := rescaleRepresentatives b L p (publicRelinearize b P Q G L hQ hLQ z E)
    let r₀ : K := firstResidual b P s A
    let r₁ : K := secondResidual b L P p s D A
    let r := pairError φ (basisRound b) s (jointInput φ P L L (L / p) z A)
    let Y := productPhase s z
    ∃ y : R, ((L / p : ℕ) : R) ∣ phase s C - y ∧
      C = publicRelinRescale b P Q G L L (L / p) hQ hLQ z E ∧
      φ y = (φ Y + (φ X / P + r₀)) / p + r₁ ∧
      r₀ + (p : K) * r₁ = (p : K) * r ∧
      (basisCenter b (L / p) y = y → decrypt b (L / p) s C = y) ∧
      ∀ (f : K →+* ℂ) (Δ : ℝ), 0 < Δ →
        f (φ y) / ((Δ : ℂ) / p) - f (φ Y) / Δ =
          (f (φ X) / P + f r₀ + (p : ℂ) * f r₁) / Δ ∧
        (f (φ X) / P + f r₀ + (p : ℂ) * f r₁) / Δ =
          (L : ℂ) / ((L : ℂ) * Δ) * (f (φ X) / P) +
          (L : ℂ) / (((L / p : ℕ) : ℂ) * Δ) * f r := by
  intro φ E D X A C r₀ r₁ r Y
  have hL := (hQ.of_dvd_nat hLQ).pos
  have hp := (hQ.of_dvd_nat hLQ).of_dvd_nat hpL
  have hs := publicKeySwitch_phase (K := K) b P Q G L hP.pos hQ hG hG3 hLQ
    s (fun _ : Unit => s ^ 2) (fun _ => z.2.2) (fun _ => a) (fun _ => e)
  simp only [target, digitError, Fintype.sum_unique] at hs
  obtain ⟨y, hy, _, he, _⟩ := separate_joint_lift (K := K) b hP hp hpL s D A Y X
    (z.2.2 * s ^ 2) (by simp [phase, productPhase, D, Y]) hs
  have hC : ((L / p : ℕ) : R) ∣ phase s C - y := by
    rw [show C = separateRoundPair b L P p D A from rescale_publicRelinearize b P Q G L p hQ hLQ z E]
    exact hy
  have hr : r₀ + (p : K) * r₁ = (p : K) * r := by
    unfold r
    rw [jointInput_same φ hP.pos hp.pos hL hpL]
    exact pairResidual_double b hP hp hpL s D A
  refine ⟨y, hC, publicRelinearize_rescale_eq_joint b hP hQ hLQ hpL G z E, he, hr,
    fun hc => (basisCenter_eq_of_dvd b hC).trans hc, ?_⟩
  intro f Δ hΔ
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hΔ' : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  constructor
  · change φ y = (φ Y + (φ X / P + r₀)) / p + r₁ at he
    simp only [he, map_add, map_div₀, map_natCast]
    field_simp
    ring
  · have hr' := congrArg f hr
    simp only [map_add, map_mul, map_natCast] at hr'
    have hn : ((L / p : ℕ) : ℂ) = (L : ℂ) / p := by
      apply (eq_div_iff hp').2
      rw [← Nat.cast_mul, Nat.div_mul_cancel hpL]
    rw [add_assoc, hr', hn]
    field_simp

end RSFBase.HomomorphicEncryption

import Artifact.Support.HomomorphicEncryption.RescaleLift
import Artifact.Support.HomomorphicEncryption.ProductLift
import Artifact.Support.HomomorphicEncryption.SlotRoundingBounds

/-! # Deterministic slot bounds for the actual lifted outputs -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {R K κ ι : Type*} [CommRing R] [Fintype κ] (b : Basis κ ℤ R)

/-- A single digit of a centered input satisfies the same bound at every level. -/
theorem norm_eval_digitVector {G : ℕ} (hG : Odd G) (L : ℕ) (σ : R →+* ℂ) (x : R)
    (j : Fin (Nat.clog G L)) :
    ‖σ (digitVector b G L x j)‖ ≤ ((G : ℝ) - 1) * slotRowL1 b σ / 2 :=
  norm_eval_basisDigit b hG σ (basisReduction b L x) j.val

/-- A deterministic bound for the collected error, after combining all uses
of a row into its actual multiplier. -/
theorem norm_eval_digitError [Fintype ι] {ℓ : ℕ} (σ : R →+* ℂ) (d e : ι → Fin ℓ → R) :
    ‖σ (digitError d e)‖ ≤ ∑ i, ∑ j, ‖σ (d i j)‖ * ‖σ (e i j)‖ := by
  simp only [digitError, map_sum, map_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)

variable [IsDomain R] [CharZero R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]

/-- Exact lift and the improved normalized rounding estimate for rescaling.
In particular p = 1 adds zero error. -/
theorem publicRescale_estimate (L p : ℕ) (hp : Odd p) (hpL : p ∣ L) (s : R) (c : R × R)
    (y : R) (hy : (L : R) ∣ phase s c - y) :
    let φ := algebraMap R K
    let C := rescaleRepresentatives b L p c
    let r := pairError φ (basisRound b) s (pairDiv φ p (reducePair (basisReduction b) L c))
    ∃ z : R, ((L / p : ℕ) : R) ∣ phase s C - z ∧ φ z = φ y / p + r ∧
      (basisCenter b (L / p) z = z → decrypt b (L / p) s C = z) ∧
      ∀ (f : K →+* ℂ) (Δ : ℝ), 0 < Δ →
        f (φ z) / ((Δ : ℂ) / p) - f (φ y) / Δ = (p : ℂ) * f r / Δ ∧
        ‖f (φ z) / ((Δ : ℂ) / p) - f (φ y) / Δ‖ ≤
          ((p : ℝ) - 1) * slotRoundBound b (f.comp φ) s / Δ := by
  intro φ C r
  obtain ⟨z, hz, he, hc, hn⟩ := publicRescale_lift (K := K) b L p hp.pos hpL s c y hy
  refine ⟨z, hz, he, hc, fun f Δ hΔ => ⟨hn f Δ hΔ, ?_⟩⟩
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hr := norm_eval_pairError_div b hp f s (reducePair (basisReduction b) L c)
  rw [hn f Δ hΔ, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hΔ]
  apply div_le_div_of_nonneg_right _ hΔ.le
  refine (mul_le_mul_of_nonneg_left hr hp'.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hp'.ne']

/-- The error term of an arbitrary integral weighted sum after key switching. -/
theorem switch_estimate_arbitrary [Fintype ι] {ℓ : ℕ} (P Q G L : ℕ)
    (hP : 0 < P) (hLQ : L ∣ Q) (s : R) (F : ι → R) (d a e : ι → Fin ℓ → R) :
    let φ := algebraMap R K
    let A := accumulator (basisReduction b) P Q G L s F d a e
    let T := ∑ i, ∑ j, (G : R) ^ j.val * d i j * F i
    let E := φ (digitError d e) / P + firstResidual b P s A
    ∃ z : R, (L : R) ∣ phase s (divideAndRound b L P A) - z ∧ φ z = φ T + E ∧
      ∀ f : K →+* ℂ, ‖f E‖ ≤ slotRoundBound b (f.comp φ) s +
        1 / (P : ℝ) * ∑ i, ∑ j, ‖f (φ (d i j))‖ * ‖f (φ (e i j))‖ := by
  intro φ A T E
  obtain ⟨z, hz, he⟩ := switch_lift_arbitrary (K := K) b P Q G L hP hLQ s F d a e
  refine ⟨z, hz, he, fun f => ?_⟩
  have hr := norm_eval_pairError b f s (pairDiv φ P A)
  unfold E
  rw [map_add, map_div₀, map_natCast, add_comm (slotRoundBound _ _ _)]
  refine (norm_add_le _ _).trans (add_le_add ?_ hr)
  rw [norm_div, Complex.norm_natCast, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (norm_eval_digitError (f.comp φ) d e) (by positivity)

/-- At a general key level and output modulus the preliminary projection is a
single rounded element and the final operation rounds two elements separately. -/
theorem publicProduct_joint_estimate (P Q G L L' n : ℕ) (hP : 0 < P) (hQ : Odd Q)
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
      ∀ f : K →+* ℂ, ‖f r‖ ≤ slotRoundBound b (f.comp φ) s ∧
        ‖f ec‖ ≤ slotRowL1 b (f.comp φ) / 2 ∧
        ∀ (Δ : ℝ), 0 < Δ →
          f (φ y) / ((n : ℂ) * Δ / L) - f (φ Y) / Δ =
            (L : ℂ) / ((L' : ℂ) * Δ) * (f ec * f (φ s) ^ 2 + f (φ X) / P) +
            (L : ℂ) / ((n : ℂ) * Δ) * f r := by
  intro φ E c X A C ec r Y
  obtain ⟨y, hy, he, hc, hn'⟩ := publicProduct_joint_lift (K := K) b P Q G L L' n
    hP hQ hG hG3 hL hL'Q hn s z a e
  refine ⟨y, hy, he, hc, fun f => ⟨norm_eval_pairError b f s _, ?_, hn' f⟩⟩
  have h := norm_eval_roundError b f ((L' : K) * φ z.2.2 / L)
  unfold φ at h
  rw [roundError, basisRound_eq_projectRow] at h
  exact h

end RSFBase.HomomorphicEncryption

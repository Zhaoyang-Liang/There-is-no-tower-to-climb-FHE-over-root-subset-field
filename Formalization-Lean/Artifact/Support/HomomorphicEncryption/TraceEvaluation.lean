import Artifact.Support.HomomorphicEncryption.TraceLifts
import Artifact.Support.HomomorphicEncryption.TraceMatrix
import Artifact.Support.HomomorphicEncryption.FreshPhase

/-! # Exact normalized identities of the public trace transform -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Matrix Module

variable {K : Type*} [Field K] [CharZero K]

/-- Apply an embedding to the separate and joint formulas and divide by
the output scale. Both residuals are exact signed differences. -/
theorem eval_separate_joint (f : K →+* ℂ) (P p : ℕ) (Δ' : ℝ) (Y X z r₀ r₁ r : K)
    (hs : z = (Y + (X / P + r₀)) / p + r₁)
    (hj : z = Y / p + X / ((P : K) * p) + r) :
    f z / Δ' = f Y / ((p : ℂ) * Δ') +
      (f (X / P + r₀) / ((p : ℂ) * Δ') + f r₁ / Δ') ∧
    f (X / P + r₀) / ((p : ℂ) * Δ') + f r₁ / Δ' =
      f X / ((P : ℂ) * p * Δ') + f r / Δ' := by
  have he : f z / Δ' = f Y / ((p : ℂ) * Δ') +
      (f (X / P + r₀) / ((p : ℂ) * Δ') + f r₁ / Δ') := by
    simp only [hs, map_add, map_mul, mul_assoc, map_div₀, map_natCast, add_div, div_div, add_assoc]
  refine ⟨he, add_left_cancel (he.symm.trans ?_)⟩
  simp only [hj, map_add, map_div₀, map_natCast, map_mul, add_div, div_div, add_assoc]

variable {R B ι S κ τ : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [Algebra R K] [IsFractionRing R K] [CommRing B] [Algebra R B]
  [Finite κ] [Fintype ι] [Fintype S] [DecidableEq S] [Fintype τ]
  {J : S → Type*} [∀ T, Fintype (J T)]
  (b : Basis κ ℤ R) (σ : R →+* B) (tr : B →ₗ[R] R) (t : Basis τ R B)
  (ev : S → (K →+* ℂ)) (N : ∀ T, J T → S) (grid : ∀ T, J T → (B →+* ℂ))

/-- Exact output-lift identity at input scales Δᵢ. The claimed output is
an actual ring element, and the equality with decryption is conditional
only on centering the lift at the final modulus. -/
def TraceOutputFormula (Δ : ι → ℝ) : Prop :=
  ∀ (P Q G L p : ℕ), Odd P → ∀ hQ : Odd Q, Odd G → 3 ≤ G → ∀ hLQ : L ∣ Q, p ∣ L →
  ∀ (s : R) (d : ι → R) (w : ι → B) (c : ι → R × R) (y : ι → R),
    (∀ i, (L : R) ∣ phase s (c i) - y i) →
  ∀ (a e : τ → Fin (Nat.clog G Q) → R) (Δ' : ℝ), 0 < Δ' →
  ∀ (M : Matrix S (ι × S) ℂ) (x ε : ι × S → ℂ),
    (∀ l : ι × S, ev l.2 (algebraMap R K (y l.1)) / (Δ l.1 : ℂ) = x l + ε l) →
    let φ := algebraMap R K
    let E := evaluationRows P Q G s (traceTargets σ t s) a e
    let D := traceDirect σ tr d w c
    let A := traceAccumulator b σ tr t P Q G L hQ hLQ w c E
    let C := traceOutput b σ tr t P Q G L p hQ hLQ d w c E
    let X := traceDigitSum b σ tr t Q G L hQ hLQ w c e
    let M' := normalizedTraceMatrix ev N grid d w (fun i => p * Δ' / Δ i)
    let r₀ : K := firstResidual b P s A
    let r₁ : K := secondResidual b L P p s D A
    let r : K := jointResidual b P p s D A
    ∃ z : R,
      ((L / p : ℕ) : R) ∣ phase s C - z ∧
      C = jointRoundPair b L P p D A ∧
      (basisCenter b (L / p) z = z → decrypt b (L / p) s C = z) ∧
      ∀ T, let n := ev T (φ X / P + r₀) / ((p : ℂ) * Δ') + ev T r₁ / Δ'
           ev T (φ z) / Δ' - (M *ᵥ x) T =
             (M' *ᵥ ε) T + ((M' - M) *ᵥ x) T + n ∧
           n = (ev T (φ X) / P + ev T r₀) / ((p : ℂ) * Δ') + ev T r₁ / Δ' ∧
           n = ev T (φ X) / ((P : ℂ) * p * Δ') + ev T r / Δ'

/-- The result is derived from a trace-evaluation identity and the actual
public rows, without assuming either an output lift or a phase formula. -/
theorem traceOutput_formula (ht : TraceEvaluation ev N grid σ tr)
    (Δ : ι → ℝ) (hΔ : ∀ i, 0 < Δ i) :
    TraceOutputFormula b σ tr t ev N grid Δ := by
  intro P Q G L p hP hQ hG hG3 hLQ hpL s d w c y hy a e Δ' _ M x ε hin φ E D A C X M' r₀ r₁ r
  have hp := (hQ.of_dvd_nat hLQ).of_dvd_nat hpL
  obtain ⟨z, hz, _, hs, hj⟩ := traceOutput_lift (K := K) b σ tr t
    P Q G L p hP hQ hG hG3 hLQ hpL s d w c y hy a e
  refine ⟨z, hz, separateRoundPair_eq_joint b hP hp hpL D A,
    fun hcenter => (basisCenter_eq_of_dvd b hz).trans hcenter, ?_⟩
  intro T n
  have hh := normalizedTraceMatrix_mulVec ev N grid σ tr ht d w y p Δ' Δ hΔ x ε hin T
  obtain ⟨he, hn⟩ := eval_separate_joint (ev T) P p Δ' (φ (traceTransform σ tr d w y))
    (φ X) (φ z) r₀ r₁ r hs hj
  refine ⟨?_, ?_, hn⟩
  · change ev T (φ z) / Δ' = ev T (φ (traceTransform σ tr d w y)) / ((p : ℂ) * Δ') + n at he
    change (M' *ᵥ (x + ε)) T = ev T (φ (traceTransform σ tr d w y)) / ((p : ℂ) * Δ') at hh
    rw [he, ← hh, mulVec_add, sub_mulVec, Pi.add_apply, Pi.sub_apply]
    abel
  · unfold n
    rw [map_add, map_div₀, map_natCast]

/-- The common-scale case uses the same public computation and the same
normalization p Δ'/Δ in every column block. -/
theorem traceOutput_formula_uniform (ht : TraceEvaluation ev N grid σ tr)
    (ι : Type*) [Fintype ι] (Δ : ℝ) (hΔ : 0 < Δ) :
    TraceOutputFormula b σ tr t ev N grid (fun _ : ι => Δ) :=
  traceOutput_formula b σ tr t ev N grid ht _ (fun _ => hΔ)

end RSFBase.HomomorphicEncryption

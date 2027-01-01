import Artifact.Article.Bootstrap.EvalRecoveryScalar
import Artifact.Article.Bootstrap.EvalRecoveryUnpack

/-! # Deterministic accuracy of coefficient recovery after inverse interpolation -/

namespace RSF
open RSFBase Set
open scoped ComplexConjugate Real

variable {m : ℕ} {α : Fin m → ℂ} {J η ηmax E : ℝ} {F : ℂ → ℂ}
variable (hm : 3 ≤ m) (hev : Even m) (hα : Function.Injective α)
  (hc : ∀ i, conj (α i) = α i.rev)
include hev hα hc

/-- Exact inverse interpolation after six squares and subtraction of one. -/
theorem evalRecovery_formula (F : ℂ → ℂ) (t : powersetCard (Fin m) 3 → ℂ)
    (T : powersetCard (Fin m) 3) :
    unpackEvalOutputs hm α F t 0 T =
      (-(slotRecoverySign T : ℂ) * Complex.I *
        (F ((slotRecoverySign T : ℂ) * Complex.I * t T) ^ 64 - 1)).re / (2 * π) := by
  rw [evalRecovery_unpack_perturbed hm hev hα hc, Pi.zero_apply, add_zero]

/-- With no perturbation and exact exponentiation, arbitrary integer lifts
drop out of the recovered coefficients, on both branches. -/
theorem evalRecovery_ideal (hJ : 0 ≤ J) (x : powersetCard (Fin m) 3 → ℝ)
    (h : powersetCard (Fin m) 3 → ℤ) :
    let ξ := fun T => (((x T + h T) / (J + 2) : ℝ) : ℂ)
    let y := fun T => (slotRecoverySign T : ℂ) * Complex.I * ξ T
    let ω₀ := 2 * π * (J + 2)
    ∀ T, F (y T) = Complex.exp (((ω₀ / 64 : ℝ) : ℂ) * y T) →
      unpackEvalOutputs hm α F ξ 0 T = scaledSin (x T) := by
  intro ξ y ω₀ T hF
  rw [evalRecovery_formula hm hev hα hc]
  exact evalRecovery_scalar_ideal (F := F) hJ (slotRecoverySign_cases T) (x T) (h T) hF

/-- Any evaluator with the signed rectangle bound satisfies the deterministic
coefficient estimate after the actual pair of inverse interpolations. -/
theorem evalRecovery (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ)
    (ζ : powersetCard (Fin m) 3 → ℂ) (hx : ∀ T, |x T| ≤ 1 / 8)
    (hh : ∀ T, |(h T : ℝ)| ≤ J) (hζ : ∀ T, ‖ζ T‖ ≤ η) (hη : η ≤ ηmax)
    (hF : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → EvalRectangleBound F J ε E ηmax) :
    let t := fun T => (((x T + h T) / (J + 2) : ℝ) : ℂ) + ζ T
    let ω₀ := 2 * π * (J + 2)
    ∀ T, |unpackEvalOutputs hm α F t 0 T - x T| ≤
      (2 * π) ^ 2 / 6 * |x T| ^ 3 + (E + ω₀ * η * Real.exp (ω₀ * η)) / (2 * π) := by
  intro t ω₀ T
  rw [evalRecovery_formula hm hev hα hc]
  exact evalRecovery_scalar (hx T) (hh T) (hζ T) hη (slotRecoverySign_cases T)
    (hF _ (slotRecoverySign_cases T))

/-- Apply any of the four certified scalar schedules directly to the inverse
interpolation, without an additional approximation assumption. -/
theorem ScalarApproximation.evalRecovery_unpack {a : EvalScale.Input} {N : ℕ} {E₀ : ℝ}
    (ha : ScalarApproximation a N E₀ E)
    (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ)
    (ζ : powersetCard (Fin m) 3 → ℂ) (hx : ∀ T, |x T| ≤ 1 / 8)
    (hh : ∀ T, |(h T : ℝ)| ≤ N) (hζ : ∀ T, ‖ζ T‖ ≤ η) (hη : η ≤ 1 / 2 ^ 24) :
    let t := fun T => (((x T + h T) / ((N : ℝ) + 2) : ℝ) : ℂ) + ζ T
    let ω₀ := 2 * π * ((N : ℝ) + 2)
    ∀ T, |unpackEvalOutputs hm α a.value t 0 T - x T| ≤
      (2 * π) ^ 2 / 6 * |x T| ^ 3 + (E + ω₀ * η * Real.exp (ω₀ * η)) / (2 * π) :=
  RSF.evalRecovery hm hev hα hc x h ζ hx hh hζ hη (fun _ => ha.rectangleBound)

end RSF

import Artifact.Article.Encoding.TripleWeights
import Artifact.Support.Analysis.GainDual

/-! # Optimal sensitivities and dual weights for the triple evaluation matrix -/

noncomputable section
namespace RSF
open RSFBase Matrix Set
open scoped Classical

variable {m : ℕ} {α : Fin m → ℂ} {ρ θ : ℝ}

/-- The Schur row norms and the cubic interpolation coefficients satisfy
the hypotheses of proportional minimax scaling. The load is evaluated
on the actual entry bounds, including the input radius. -/
theorem tripleProportionalGains_isLeast (h : 3 ≤ m) (hv : Function.Injective α)
    (hev : Even m) (hρ : 0 < ρ) (hθ : 0 < θ) :
    let D := tripleReps m
    let _ : Nonempty D := tripleReps_nonempty h hev
    let A := tripleA α D
    let r := tripleR h α D
    let H := gainLoad A r
    let t := fun T => θ * r T / (ρ * H)
    0 < H ∧ (∀ T, 0 < t T) ∧ gainLoad A (fun T => ρ * t T) = θ ∧
      (∀ T, r T / t T = ρ * H / θ) ∧ worstSensitivity r t = ρ * H / θ ∧
      IsLeast {s : ℝ | ∃ w : D → ℝ, (∀ T, 0 < w T) ∧
        gainLoad A (fun T => ρ * w T) ≤ θ ∧ worstSensitivity r w = s} (ρ * H / θ) := by
  intro D inst A r H t
  simp only [gainLoad_scale A _ hρ.le]
  exact proportionalGains_isLeast (tripleA_nonneg α D) (tripleA_exists_pos hv D)
    hρ hθ (tripleR_pos h hv D)

/-- At every dual price, including those where a coordinate clips, the
chosen weights have a normalized feasible scaling. -/
theorem tripleDualWeights_normalize (h : 3 ≤ m) (hv : Function.Injective α)
    (hev : Even m) (hρ : 0 < ρ) (hθ : 0 < θ) (y : Fin (m - 3 + 1) → ℝ) :
    let D := tripleReps m
    let A := tripleA α D
    let r := tripleR h α D
    let K := gainDualMatrix A r (gainLoad A r)
    let v := gainDualWeights K y
    let u := fun T => r T * v T
    let t := normalizeGains A ρ θ u
    (∀ T, v T ∈ gainInterval) ∧ (∀ T, 0 < t T) ∧
      gainLoad A (fun T => ρ * t T) = θ ∧
      ∀ T, r T / t T = (ρ * gainLoad A u / θ) / v T := by
  intro D A r K v u t
  let _ : Nonempty D := tripleReps_nonempty h hev
  rw [gainLoad_scale A t hρ.le]
  exact ⟨gainDualWeights_mem K y, gainDualWeights_normalize (tripleA_nonneg α D)
    (tripleA_exists_pos hv D) (tripleR_pos h hv D) hρ hθ y⟩

/-- For the chosen representatives the dual gradient reads the slack
of the original, unscaled constraints, divided by their common budget. -/
theorem tripleNegativeDual_gradient (h : 3 ≤ m) (hv : Function.Injective α)
    (hev : Even m) (y : EuclideanSpace ℝ (Fin (m - 3 + 1))) :
    let D := tripleReps m
    let A := tripleA α D
    let r := tripleR h α D
    let H := gainLoad A r
    let K := gainDualMatrix A r H
    let v := gainDualWeights K y.ofLp
    0 < H ∧ (∀ w : D → ℝ, (∀ i, w i ∈ gainInterval) → w ≠ v →
      gainLagrangian K y.ofLp v < gainLagrangian K y.ofLp w) ∧
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin (m - 3 + 1)) => negativeGainDual K z.ofLp)
      (WithLp.toLp 2 (fun j => 1 - (∑ T, A T j * r T * v T) / H)) y := by
  intro D A r H K v
  let _ : Nonempty D := tripleReps_nonempty h hev
  have hH : 0 < H := gainLoad_pos (tripleA_nonneg α D) (tripleA_exists_pos hv D)
    (tripleR_pos h hv D)
  have he : gainDualSlack K y.ofLp = fun j => 1 - (∑ T, A T j * r T * v T) / H :=
    funext (gainDualSlack_unscaled A r H y.ofLp)
  rw [← he]
  exact ⟨hH, fun _ hw hne => gainDualWeights_strict_min K y.ofLp hw hne,
    hasGradientAt_negativeGainDual K y⟩

end RSF

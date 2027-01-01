import Artifact.Support.NoiseAnalysis.Bias
import Artifact.Support.NoiseAnalysis.Shared
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Fixed-key fresh error (L33)

Indices 0, 1, 2 denote the three fresh draws, in order.
The probability law is not restricted to successful decoding.
-/

noncomputable section
namespace RSF
open RSFBase.NoiseAnalysis MeasureTheory ProbabilityTheory Matrix

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] {Y : Fin 3 → Ω → I → ℝ}

def freshRows (a : I → ℂ) (e s : ℂ) : Fin 3 → I → ℂ :=
  ![fun i => e * a i, a, fun i => s * a i]

def freshError (a : I → ℂ) (e s : ℂ) (Y : Fin 3 → Ω → I → ℝ) (ω : Ω) :=
  e * project a (Y 0 ω) + project a (Y 1 ω) + s * project a (Y 2 ω)

omit [MeasurableSpace Ω] in
theorem freshError_eq (a : I → ℂ) (e s : ℂ) (Y : Fin 3 → Ω → I → ℝ) (ω : Ω) :
    freshError a e s Y ω = ∑ j, project (freshRows a e s j) (Y j ω) := by
  simp [Fin.sum_univ_succ, freshError, freshRows, project, Finset.mul_sum, add_assoc, mul_assoc]

def freshProxy (a : I → ℂ) (e s : ℂ) (u v : ℝ) : ℝ :=
  (∑ i, ‖a i‖ ^ 2) * (u * ‖e‖ ^ 2 + v * (1 + ‖s‖ ^ 2))

theorem freshProxy_eq (a : I → ℂ) (e s : ℂ) (u v : ℝ) :
    (∑ j, ![u, v, v] j * ∑ i, ‖freshRows a e s j i‖ ^ 2) = freshProxy a e s u v := by
  simp [Fin.sum_univ_succ, freshRows, freshProxy, mul_pow, ← Finset.mul_sum]
  ring

theorem fresh_secondMoment [DecidableEq I] (a : I → ℂ) (e s β : ℂ) (Δ : ℝ)
    (h : iIndepFun Y μ) (hz : ∀ j i, MemLp (fun ω => Y j ω i) 2 μ)
    (hc : ∀ j i, ∫ ω, Y j ω i ∂μ = 0) {τu τe : ℝ}
    (hv : ∀ j i k, covariance (fun ω => Y j ω i) (fun ω => Y j ω k) μ =
      if i = k then (![τu, τe, τe] j) ^ 2 else 0) :
    ∫ ω, ‖β + freshError a e s Y ω / Δ‖ ^ 2 ∂μ =
      ‖β‖ ^ 2 + freshProxy a e s (τu ^ 2) (τe ^ 2) / Δ ^ 2 := by
  simp_rw [freshError_eq]
  have hi (j) := project_memLp (freshRows a e s j) (hz j)
  have hm : MemLp (fun ω => ∑ j, project (freshRows a e s j) (Y j ω)) 2 μ :=
    memLp_finsetSum _ (fun j _ => hi j)
  have h₀ : ∫ ω, ∑ j, project (freshRows a e s j) (Y j ω) ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ => (hi j).integrable (by norm_num)]
    exact Finset.sum_eq_zero fun j _ => project_centered _ (hz j) (hc j)
  rw [biased_scaled_secondMoment β Δ hm h₀, independent_isotropic _ h hz hc hv, ← freshProxy_eq]
  have he : (fun j => (![τu, τe, τe] j) ^ 2) = ![τu^2, τe^2, τe^2] := by
    funext j; fin_cases j <;> rfl
  simp_rw [← he]

theorem fresh_tail (a : I → ℂ) (e s β : ℂ) {Δ t : ℝ} (hΔ : 0 < Δ) (ht : ‖β‖ < t)
    (h : iIndepFun Y μ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : ∀ j, IsotropicMGF μ (Y j) (![u,v,v] j)) :
    μ.real {ω | t < ‖β + freshError a e s Y ω / Δ‖} ≤
      gaussianTail 4 (freshProxy a e s u v) (Δ * (t - ‖β‖)) := by
  have hpos (j : Fin 3) : 0 ≤ ![u,v,v] j := by fin_cases j <;> first | exact hu | exact hv
  rw [← freshProxy_eq]
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (independent_complex_tail h hpos hs (freshRows a e s) (mul_nonneg hΔ.le (sub_nonneg.mpr ht.le)))
  intro ω hω
  have h' := scaled_exceeds β (freshError a e s Y ω) hΔ (t := t) hω
  rw [freshError_eq] at h'
  exact h'

end RSF

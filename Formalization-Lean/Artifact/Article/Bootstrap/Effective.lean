import Artifact.Support.NoiseAnalysis.JointProxy
import Artifact.Support.NoiseAnalysis.RowComposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation

/-! # Effective linear map of the four stacked contributions (U24) -/

noncomputable section
namespace RSF
open RSFBase.NoiseAnalysis Matrix Real

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

/-- Stacked order: real forward error, imaginary forward error,
imaginary evaluator error, real return error. -/
def stageWeights (J : ℝ) (x ε : I → ℝ) (i : I) : Fin 4 → ℝ :=
  ![(J+2) * cos (2*π*x i), -(J+2) * (ε i * sin (2*π*x i)), ε i / (2*π), 1]

def stageVariance (σC σE σB : ℝ) : Fin 4 → ℝ := ![σC^2,σC^2,σE^2,σB^2]

def effectiveVariance (J σC σE σB : ℝ) :=
  (J+2)^2 * σC^2 + σE^2 / (4*π^2) + σB^2

def effectiveMap (J : ℝ) (x ε : I → ℝ) (Z : Matrix (Fin 4 × I) K ℝ) :=
  stageMix (stageWeights J x ε) * Z

omit [Fintype K] in
theorem effectiveMap_apply (J : ℝ) (x ε : I → ℝ) (Z : Matrix (Fin 4 × I) K ℝ) (i : I) (k : K) :
    effectiveMap J x ε Z i k =
      (J+2) * (cos (2*π*x i) * Z (0,i) k - (ε i * sin (2*π*x i)) * Z (1,i) k) +
      ε i * Z (2,i) k / (2*π) + Z (3,i) k := by
  rw [effectiveMap, stageMix_apply]
  simp [stageWeights, Fin.sum_univ_succ]
  ring

omit [Fintype I] [DecidableEq I] in
theorem effective_row (J σC σE σB : ℝ) (x ε : I → ℝ) (i : I) (he : ε i = 1 ∨ ε i = -1) :
    (∑ j, stageVariance σC σE σB j * stageWeights J x ε i j ^ 2) =
      effectiveVariance J σC σE σB := by
  have he' : ε i ^ 2 = 1 := by rcases he with h | h <;> simp [h]
  have h := sin_sq_add_cos_sq (2 * π * x i)
  simp [stageWeights, stageVariance, effectiveVariance, Fin.sum_univ_succ, mul_pow, div_pow, he']
  rw [show sin (2*π*x i)^2 = 1 - cos (2*π*x i)^2 by linarith]
  ring

theorem effective_proxy (J σC σE σB : ℝ) (x ε : I → ℝ) (he : ∀ i, ε i = 1 ∨ ε i = -1)
    (Z : Matrix (Fin 4 × I) K ℝ) (S : Matrix K K ℝ)
    (h : (diagonal (fun p : Fin 4 × I => stageVariance σC σE σB p.1) -
      Z * S * Zᵀ).PosSemidef) :
    let H := effectiveMap J x ε Z
    (diagonal (fun _ : I => effectiveVariance J σC σE σB) - H * S * Hᵀ).PosSemidef := by
  have hb := stageMix_bound (stageWeights J x ε) (stageVariance σC σE σB) Z h
  simp_rw [fun i => effective_row J σC σE σB x ε i (he i)] at hb
  exact hb

theorem effective_slot (J : ℝ) (x ε : I → ℝ) (Z : Matrix (Fin 4 × I) K ℝ)
    (X : K → ℝ) (s : I → ℂ) (b : ℂ) :
    project (b • pullRow s (effectiveMap J x ε Z)) X =
      b * project s (effectiveMap J x ε Z *ᵥ X) := by
  rw [project_scale, project_pull]

end RSF

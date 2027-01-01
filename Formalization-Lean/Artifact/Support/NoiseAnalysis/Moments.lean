import Artifact.Support.NoiseAnalysis.Linear
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-! # Complex covariance for a common vector of random sources -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory Matrix
open scoped ComplexConjugate

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def secondMoment (μ : Measure Ω) (X : Ω → I → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ∫ ω, X ω i * conj (X ω j) ∂μ

def centered (μ : Measure Ω) (X : Ω → I → ℂ) (ω : Ω) (i : I) : ℂ :=
  X ω i - ∫ t, X t i ∂μ

def covarianceMatrix (μ : Measure Ω) (X : Ω → I → ℂ) : Matrix I I ℂ :=
  secondMoment μ (centered μ X)

theorem secondMoment_diag (μ : Measure Ω) (X : Ω → I → ℂ) (i : I) :
    secondMoment μ X i i = ((∫ ω, ‖X ω i‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [secondMoment, of_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal]

variable [Fintype I] {X : Ω → I → ℂ}

theorem secondMoment_map (A : Matrix J I ℂ) (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    secondMoment μ (fun ω => A *ᵥ X ω) = A * secondMoment μ X * Aᴴ := by
  apply Matrix.ext
  intro p q
  have hi (i j : I) : Integrable (fun ω => A p i * (X ω i * conj (X ω j)) * conj (A q j)) μ :=
    (((hX i).integrable_mul (hX j).star).const_mul _).mul_const _
  have hsum (j : I) : Integrable
      (fun ω => ∑ i, A p i * (X ω i * conj (X ω j)) * conj (A q j)) μ :=
    integrable_finsetSum _ fun i _ => hi i j
  have h (ω : Ω) : (A *ᵥ X ω) p * conj ((A *ᵥ X ω) q) =
      ∑ j, ∑ i, A p i * (X ω i * conj (X ω j)) * conj (A q j) := by
    simp only [mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [secondMoment, of_apply]
  simp_rw [h]
  rw [integral_finsetSum _ (fun j _ => hsum j), mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => hi i j), mul_apply, Finset.sum_mul]
  simp only [secondMoment, of_apply, conjTranspose_apply, Complex.star_def, integral_mul_const,
    integral_const_mul]

variable [IsFiniteMeasure μ]

theorem centered_map (A : Matrix J I ℂ) (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    centered μ (fun ω => A *ᵥ X ω) = fun ω => A *ᵥ centered μ X ω := by
  funext ω j
  simp only [centered, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun i _ => ((hX i).const_mul (A j i)).integrable (by norm_num)]
  simp only [integral_const_mul]

/-- No independence requirement. Both the covariance and its off-diagonal terms propagate. -/
theorem covariance_map (A : Matrix J I ℂ) (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    covarianceMatrix μ (fun ω => A *ᵥ X ω) = A * covarianceMatrix μ X * Aᴴ := by
  rw [covarianceMatrix, centered_map A hX, covarianceMatrix]
  exact secondMoment_map _ fun i => (hX i).sub (memLp_const _)

section realRows
open ProbabilityTheory

/-- A complex row acting on a vector whose coordinates are real. -/
def project (a : I → ℂ) (x : I → ℝ) : ℂ := ∑ i, a i * (x i : ℂ)

/-- Real part of the Hermitian quadratic form for a real covariance matrix. -/
def rowQuadratic (a : I → ℂ) (S : Matrix I I ℝ) : ℝ :=
  ∑ j, ∑ i, (a i * (S i j : ℂ) * conj (a j)).re

variable {Y : Ω → I → ℝ}

omit [IsFiniteMeasure μ] in
theorem project_memLp (a : I → ℂ) (h : ∀ i, MemLp (fun ω => Y ω i) 2 μ) :
    MemLp (fun ω => project a (Y ω)) 2 μ :=
  memLp_finsetSum _ fun i _ => ((h i).ofReal (K := ℂ)).const_mul (a i)

theorem project_centered (a : I → ℂ) (h : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (h₀ : ∀ i, ∫ ω, Y ω i ∂μ = 0) : ∫ ω, project a (Y ω) ∂μ = 0 := by
  simp only [project]
  rw [integral_finsetSum (f := fun i ω => a i * (Y ω i : ℂ)) Finset.univ fun i _ => (((h i).ofReal (K := ℂ)).const_mul (a i)).integrable
    (by norm_num)]
  simp only [integral_const_mul, integral_complex_ofReal, h₀, Complex.ofReal_zero, mul_zero,
    Finset.sum_const_zero]

omit [IsFiniteMeasure μ] in
theorem project_secondMoment (a : I → ℂ) (h : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (h₀ : ∀ i, ∫ ω, Y ω i ∂μ = 0) {S : Matrix I I ℝ}
    (hc : ∀ i j, covariance (fun ω => Y ω i) (fun ω => Y ω j) μ = S i j) :
    ∫ ω, ‖project a (Y ω)‖ ^ 2 ∂μ = rowQuadratic a S := by
  let Z : Ω → I → ℂ := fun ω i => Y ω i
  let A : Matrix Unit I ℂ := Matrix.of fun _ => a
  have hs (i j : I) : secondMoment μ Z i j = (S i j : ℂ) := by
    rw [← hc i j]
    simp only [secondMoment, of_apply, Z, covariance, h₀, sub_zero, Complex.conj_ofReal,
      ← Complex.ofReal_mul, integral_complex_ofReal]
  have hZ : ∀ i, MemLp (fun ω => Z ω i) 2 μ := fun i => (h i).ofReal
  have he := secondMoment_diag μ (fun ω => A *ᵥ Z ω) ()
  rw [secondMoment_map A hZ, mul_apply] at he
  have ht := congrArg Complex.re he.symm
  simp only [Complex.ofReal_re, Complex.re_sum, mul_apply, Finset.sum_mul, hs, conjTranspose_apply,
    Complex.star_def, of_apply, A] at ht
  exact ht

theorem rowQuadratic_diag [DecidableEq I] (a : I → ℂ) (v : ℝ) :
    rowQuadratic a (diagonal (fun _ => v)) = v * ∑ i, ‖a i‖ ^ 2 := by
  rw [rowQuadratic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j, diagonal_apply_eq, mul_comm (a j), mul_assoc, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · intro i _ hij
    simp [diagonal_apply_ne _ hij]
  · simp

omit [IsFiniteMeasure μ] in
theorem project_isotropic [DecidableEq I] (a : I → ℂ)
    (h : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (h₀ : ∀ i, ∫ ω, Y ω i ∂μ = 0)
    {v : ℝ} (hc : ∀ i j, covariance (fun ω => Y ω i) (fun ω => Y ω j) μ =
      diagonal (fun _ => v) i j) :
    ∫ ω, ‖project a (Y ω)‖ ^ 2 ∂μ = v * ∑ i, ‖a i‖ ^ 2 :=
  (project_secondMoment a h h₀ hc).trans (rowQuadratic_diag _ _)

end realRows
end RSFBase.NoiseAnalysis

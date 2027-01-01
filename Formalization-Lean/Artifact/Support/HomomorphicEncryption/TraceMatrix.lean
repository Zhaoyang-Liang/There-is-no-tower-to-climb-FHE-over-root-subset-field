import Artifact.Support.HomomorphicEncryption.TraceTerms
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp

/-! # The stacked matrix associated with diagonal terms and weighted traces -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Matrix

variable {R K B ι S : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommRing B] [DecidableEq S] {J : S → Type*} [∀ T, Fintype (J T)]
  (ev : S → (K →+* ℂ)) (N : ∀ T, J T → S) (grid : ∀ T, J T → (B →+* ℂ))

/-- Stack all input blocks, placing the diagonal weight and one entry per neighbor. -/
def traceMatrix (d : ι → R) (w : ι → B) : Matrix S (ι × S) ℂ :=
  Matrix.of fun T l =>
    (if T = l.2 then ev T (algebraMap R K (d l.1)) else 0) +
      ∑ j, if N T j = l.2 then grid T j (w l.1) else 0

/-- The rounded map has a possibly different encoding scale in each input block. -/
def normalizedTraceMatrix (d : ι → R) (w : ι → B) (scale : ι → ℝ) : Matrix S (ι × S) ℂ :=
  Matrix.of fun T l => traceMatrix ev N grid d w T l / (scale l.1 : ℂ)

theorem normalizedTraceMatrix_diag (d : ι → R) (w : ι → B) (scale : ι → ℝ)
    (T : S) (hN : ∀ j, N T j ≠ T) (l : ι) :
    normalizedTraceMatrix ev N grid d w scale T (l,T) =
      ev T (algebraMap R K (d l)) / (scale l : ℂ) := by
  simp [normalizedTraceMatrix, traceMatrix, hN]

theorem normalizedTraceMatrix_neighbor (d : ι → R) (w : ι → B) (scale : ι → ℝ)
    (T : S) (hN : ∀ j, N T j ≠ T) (hinj : Function.Injective (N T)) (l : ι) (j : J T) :
    normalizedTraceMatrix ev N grid d w scale T (l,N T j) =
      grid T j (w l) / (scale l : ℂ) := by
  classical
  simp [normalizedTraceMatrix, traceMatrix, (hN j).symm, hinj.eq_iff]

theorem normalizedTraceMatrix_zero (d : ι → R) (w : ι → B) (scale : ι → ℝ)
    (T U : S) (hTU : T ≠ U) (hN : ∀ j, N T j ≠ U) (l : ι) :
    normalizedTraceMatrix ev N grid d w scale T (l,U) = 0 := by
  simp [normalizedTraceMatrix, traceMatrix, hTU, hN]

variable [Algebra R B]

/-- Exact weighted-trace evaluation in a fixed embedding. -/
def TraceEvaluation (σ : R →+* B) (tr : B →ₗ[R] R) : Prop :=
  ∀ T x z, ev T (algebraMap R K (tr (z * σ x))) =
    ∑ j, grid T j z * ev (N T j) (algebraMap R K x)

variable [Fintype ι] [Fintype S] (σ : R →+* B) (tr : B →ₗ[R] R)

/-- Unnormalized matrix multiplication is the simultaneous evaluation
of every direct term and every weighted trace in the coefficient ring. -/
theorem traceMatrix_mulVec (ht : TraceEvaluation ev N grid σ tr)
    (d : ι → R) (w : ι → B) (y : ι → R) (T : S) :
    (traceMatrix ev N grid d w *ᵥ fun l => ev l.2 (algebraMap R K (y l.1))) T =
      ev T (algebraMap R K (traceTransform σ tr d w y)) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, traceTransform, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_add, map_mul, map_mul, ht T]
  simp only [traceMatrix, of_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Each block uses p Δ' / Δᵢ, so all input scales give the same overall multiplier. -/
theorem normalizedTraceMatrix_mulVec (ht : TraceEvaluation ev N grid σ tr)
    (d : ι → R) (w : ι → B) (y : ι → R) (p : ℕ) (Δ' : ℝ)
    (Δ : ι → ℝ) (hΔ : ∀ i, 0 < Δ i) (x ε : ι × S → ℂ)
    (hin : ∀ l : ι × S, ev l.2 (algebraMap R K (y l.1)) / (Δ l.1 : ℂ) = x l + ε l)
    (T : S) :
    let M := normalizedTraceMatrix ev N grid d w (fun i => p * Δ' / Δ i)
    (M *ᵥ (x + ε)) T =
      ev T (algebraMap R K (traceTransform σ tr d w y)) / ((p : ℂ) * Δ') := by
  intro M
  rw [← traceMatrix_mulVec ev N grid σ tr ht d w y T]
  simp only [M, normalizedTraceMatrix, mulVec, dotProduct, of_apply, Pi.add_apply,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [div_eq_mul_inv _ ((p : ℂ) * Δ'), Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hin l]
  have h : (Δ l.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΔ l.1).ne'
  rw [← div_eq_mul_inv, div_div_eq_mul_div, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ h]

end RSFBase.HomomorphicEncryption

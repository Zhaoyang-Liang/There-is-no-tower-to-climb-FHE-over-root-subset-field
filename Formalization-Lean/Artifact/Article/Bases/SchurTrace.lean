import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Trace.Basic
import Artifact.Support.LinearAlgebra.SchurSum
import Artifact.Article.Bases.SchurMatrix

/-! # Schur evaluation sums with the cross-product denominator -/

namespace RSF
open RSFBase Set Module

variable {k m : ℕ} {F : Type*} [Field F]

/-- Only the top rectangular tuple has nonzero weighted sum, and the sum is one. -/
theorem schurMatrix_sum_div_crossProduct (h : k ≤ m) {v : Fin m → F}
    (hv : Function.Injective v) (J : powersetCard (Fin m) k) :
    (∑ T, schurMatrix h v T J / crossProduct v T.val) =
      if ∀ i, ((tupleSubsetEquiv h).symm J i).val = m - k then 1 else 0 :=
  sum_schurValue_div_crossProduct h hv ((tupleSubsetEquiv h).symm J)

/-- In particular this trace value comes from an integer in any characteristic. -/
theorem schurMatrix_sum_div_crossProduct_int (h : k ≤ m) {v : Fin m → F}
    (hv : Function.Injective v) (J : powersetCard (Fin m) k) :
    ∃ z : ℤ, (∑ T, schurMatrix h v T J / crossProduct v T.val) = (z : F) := by
  rw [schurMatrix_sum_div_crossProduct h hv]
  split
  · exact ⟨1, Int.cast_one.symm⟩
  · exact ⟨0, Int.cast_zero.symm⟩

/-- Integer linearity extends the Schur column identity to every element
of an order with the specified embedding and denominator values. -/
theorem trace_div_of_schurMatrix {k m : ℕ} (h : k ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    {A : Subalgebra ℤ K} (s : Basis (powersetCard (Fin m) k) ℤ A)
    (e : powersetCard (Fin m) k ≃ (K →ₐ[ℚ] ℂ))
    (hS : (Matrix.of fun T J => e T (s J).val) = schurMatrix h v)
    (ρ : K) (hρ : ∀ T, e T ρ = crossProduct v T.val) (x : A) :
    ∃ t : ℤ, algebraMap ℤ ℚ t = Algebra.trace ℚ K (x.val / ρ) := by
  have htr (J : powersetCard (Fin m) k) :
      ∃ t : ℤ, algebraMap ℤ ℚ t = Algebra.trace ℚ K ((s J).val / ρ) := by
    obtain ⟨z, hz⟩ := schurMatrix_sum_div_crossProduct_int h hv J
    refine ⟨z, (FaithfulSMul.algebraMap_injective ℚ ℂ) ?_⟩
    rw [← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings ℂ,
      ← Equiv.sum_comp e (fun σ => σ ((s J).val / ρ))]
    have hS' (T) : e T (s J).val = schurMatrix h v T J :=
      congrArg (fun M => M T J) hS
    simp only [map_div₀, hS', hρ, hz]
    rfl
  choose z hz using htr
  refine ⟨∑ J, s.repr x J * z J, ?_⟩
  have hx : (∑ J, s.repr x J • (s J).val) = x.val := by
    have hsum := congrArg A.val (s.sum_repr x)
    simp only [map_sum, map_zsmul] at hsum
    exact hsum
  rw [← hx, Finset.sum_div, map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, hz, smul_div_assoc, map_zsmul, Algebra.smul_def]

end RSF

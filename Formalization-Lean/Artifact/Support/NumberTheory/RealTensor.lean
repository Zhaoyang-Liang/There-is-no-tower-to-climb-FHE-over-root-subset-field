import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Real scalar extension with a chosen set of complex embeddings

The coordinate map uses any representatives which, together with their
conjugates, exhaust the complex embeddings. Surjectivity follows from the
degree and linear independence of the canonical embedding of an integral basis.
-/

noncomputable section
namespace RSFBase

open NumberField Module
open scoped TensorProduct ComplexConjugate

variable {K ι : Type*} [Field K] [NumberField K] (φ : ι → K →ₐ[ℚ] ℂ)
    (cover : ∀ σ : K →ₐ[ℚ] ℂ, ∃ i, σ = φ i ∨ ∀ x, σ x = conj (φ i x))

/-- Evaluation in the chosen embeddings, extended by real linearity. -/
def evalRealTensor : (ℝ ⊗[ℚ] K) →ₐ[ℝ] (ι → ℂ) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ _) (AlgHom.pi φ) (fun _ _ => Commute.all _ _)

@[simp]
theorem evalRealTensor_tmul (r : ℝ) (x : K) (i : ι) :
    evalRealTensor φ (r ⊗ₜ[ℚ] x) i = (r : ℂ) * φ i x := rfl

include cover in
theorem evalRealTensor_injective : Function.Injective (evalRealTensor φ) := by
  let b := (integralBasis K).baseChange ℝ
  apply LinearMap.injective_of_linearIndependent
    (f := (evalRealTensor φ).toLinearMap) b.span_eq
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h (i : ι) : ∑ j, (c j : ℂ) * φ i (integralBasis K j) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Function.comp_apply,
      AlgHom.toLinearMap_apply, b, Basis.baseChange_apply, evalRealTensor_tmul, Complex.ofReal_one,
      one_mul, Pi.zero_apply] using congrFun hc i
  have hz : ∑ j, (c j : ℂ) • canonicalEmbedding.latticeBasis K j = 0 := by
    funext σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      canonicalEmbedding.latticeBasis_apply, canonicalEmbedding.apply_at, Pi.zero_apply]
    obtain ⟨i, hi | hi⟩ := cover σ.toRatAlgHom
    · simpa only [← hi, RingHom.toRatAlgHom_apply] using h i
    · simp only [RingHom.toRatAlgHom_apply] at hi
      simpa only [hi, map_sum, map_mul, Complex.conj_ofReal, map_zero] using
        congrArg (starRingEnd ℂ) (h i)
  intro j
  exact Complex.ofReal_eq_zero.mp
    ((Fintype.linearIndependent_iff.mp (canonicalEmbedding.latticeBasis K).linearIndependent)
      _ hz j)

variable [Finite ι] (hcard : 2 * Nat.card ι = finrank ℚ K)

include cover hcard in
theorem evalRealTensor_bijective : Function.Bijective (evalRealTensor φ) := by
  let _ := Fintype.ofFinite ι
  have he : finrank ℝ (ℝ ⊗[ℚ] K) = finrank ℝ (ι → ℂ) := by
    rw [finrank_baseChange, ← hcard, finrank_pi_fintype]
    simp [Complex.finrank_real_complex, Nat.card_eq_fintype_card, mul_comm]
  have hinj := evalRealTensor_injective φ cover
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
    (f := (evalRealTensor φ).toLinearMap)).mp hinj⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- For one representative from each conjugate pair, real scalar extension
identifies the number field with the product of the complex coordinates. -/
def realTensorEquiv : (K ⊗[ℚ] ℝ) ≃ₐ[ℝ] (ι → ℂ) :=
  (Algebra.TensorProduct.commRight ℚ ℝ K).symm.trans
    (AlgEquiv.ofBijective (evalRealTensor φ) (evalRealTensor_bijective φ cover hcard))

@[simp]
theorem realTensorEquiv_tmul (x : K) (r : ℝ) (i : ι) :
    realTensorEquiv φ cover hcard (x ⊗ₜ[ℚ] r) i = (r : ℂ) * φ i x := rfl

end RSFBase

import Artifact.Support.NumberTheory.RealTensor

/-! # Scalar extension from representatives of conjugation orbits -/

namespace RSFBase

open scoped TensorProduct ComplexConjugate
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {ι : Type*} [Finite ι] (c : ι → ι) (hinv : Function.Involutive c)
    (A : Set ι) (hA : ∀ i, i ∈ A ↔ c i ∉ A)

include hinv hA in
/-- For an involution interchanging a set with its complement, both parts have equal size. -/
theorem card_representatives : 2 * Nat.card A = Nat.card ι := by
  classical
  let b : A ≃ {i : ι // i ∉ A} :=
    { toFun := fun i => ⟨c i.val, (hA i.val).mp i.property⟩
      invFun := fun i => ⟨c i.val, (hA _).mpr (by rw [hinv]; exact i.property)⟩
      left_inv := fun i => Subtype.ext (hinv i.val)
      right_inv := fun i => Subtype.ext (hinv i.val) }
  have h := Nat.card_congr (Equiv.sumCompl (fun i => i ∈ A))
  rw [Nat.card_sum, ← Nat.card_congr b, ← two_mul] at h
  exact h

include hinv hA in
/-- An indexing of the embeddings by an involutive set gives the evaluation isomorphism
on any chosen set containing one element of each two-element conjugation orbit. -/
theorem realTensorOfReps {K : Type*} [Field K] [NumberField K]
    (e : ι ≃ (K →ₐ[ℚ] ℂ))
    (he : ∀ i, (starRingEnd ℂ).toRatAlgHom.comp (e i) = e (c i)) :
    ∃ E : (K ⊗[ℚ] ℝ) ≃ₐ[ℝ] (A → ℂ),
      ∀ (x : K) (r : ℝ) (i : A), E (x ⊗ₜ[ℚ] r) i = (r : ℂ) * e i.val x := by
  let φ : A → K →ₐ[ℚ] ℂ := fun i => e i.val
  have cover (σ : K →ₐ[ℚ] ℂ) : ∃ i, σ = φ i ∨ ∀ x, σ x = conj (φ i x) := by
    obtain ⟨a, rfl⟩ := e.surjective σ
    by_cases h : a ∈ A
    · exact ⟨⟨a, h⟩, Or.inl rfl⟩
    · have h' : c a ∈ A := (hA _).mpr (by rw [hinv]; exact h)
      have he' := he (c a)
      rw [hinv] at he'
      exact ⟨⟨c a, h'⟩, Or.inr fun x => DFunLike.congr_fun he'.symm x⟩
  have hcard : 2 * Nat.card A = Module.finrank ℚ K := by
    rw [card_representatives c hinv A hA, Nat.card_congr e, Nat.card_eq_fintype_card,
      AlgHom.card]
  exact ⟨realTensorEquiv φ cover hcard, realTensorEquiv_tmul φ cover hcard⟩

end RSFBase

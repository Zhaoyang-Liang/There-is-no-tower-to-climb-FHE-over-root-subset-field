import Mathlib.FieldTheory.Galois.Basic

/-! # Testing pointwise stabilizers on generators -/

namespace RSFBase

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- An automorphism fixes a generated field precisely when it fixes every generator. -/
theorem fixes_adjoin_iff (S : Set E) (σ : E ≃ₐ[F] E) :
    σ ∈ (IntermediateField.adjoin F S).fixingSubgroup ↔ ∀ x ∈ S, σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun h x hx => h x (IntermediateField.subset_adjoin F S hx)
  · intro h x hx
    let K := IntermediateField.adjoin F S
    have he : σ.toAlgHom.comp K.val = K.val :=
      IntermediateField.adjoin_algHom_ext F (fun y hy => h y hy)
    exact DFunLike.congr_fun he ⟨x, hx⟩

end RSFBase

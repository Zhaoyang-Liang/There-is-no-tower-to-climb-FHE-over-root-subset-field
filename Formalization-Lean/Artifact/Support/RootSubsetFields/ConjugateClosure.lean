import Artifact.Support.RootSubsetFields.Compositum
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # The smallest conjugation-stable field and the obstruction to adjoining just i -/

namespace RSFBase

open IntermediateField Polynomial

/-- The compositum with the complex conjugate is the smallest conjugation-stable field. -/
theorem conjugate_compositum_isLeast (K : IntermediateField ℚ ℂ) :
    IsLeast {L : IntermediateField ℚ ℂ | K ≤ L ∧ L.map (starRingEnd ℂ).toRatAlgHom = L}
      (K ⊔ K.map (starRingEnd ℂ).toRatAlgHom) := by
  let c := (starRingEnd ℂ).toRatAlgHom
  have hc : c.comp c = AlgHom.id ℚ ℂ := AlgHom.ext fun z => star_star z
  refine ⟨⟨le_sup_left, ?_⟩, ?_⟩
  · change (K ⊔ K.map c).map c = K ⊔ K.map c
    rw [IntermediateField.map_sup, IntermediateField.map_map, hc, IntermediateField.map_id, sup_comm]
  · rintro L ⟨hK, hL⟩
    exact sup_le hK ((IntermediateField.map_mono c hK).trans_eq hL)

/-- Any subextension of K(i) has degree at most two over K. -/
theorem compositumDegree_le_two_of_le_adjoin_I (K L : IntermediateField ℚ ℂ)
    (hL : L ≤ K ⊔ IntermediateField.adjoin ℚ {Complex.I}) :
    compositumDegree K L ≤ 2 := by
  let M := IntermediateField.adjoin K {Complex.I}
  let _ : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional (Complex.isIntegral_I K)
  have hM : extendScalars (show K ≤ K ⊔ L from le_sup_left) ≤ M := by
    rw [extendScalars_le_iff, restrictScalars_adjoin_eq_sup]
    exact sup_le le_sup_left hL
  rw [compositumDegree, IntermediateField.relfinrank_eq_finrank_of_le
    (show K ≤ K ⊔ L from le_sup_left)]
  refine (IntermediateField.finrank_le_of_le_right hM).trans ?_
  rw [IntermediateField.adjoin.finrank (Complex.isIntegral_I K)]
  have hd := natDegree_le_natDegree (minpoly.min K Complex.I
    (monic_X_pow_add_C (1 : K) two_ne_zero) (by simp))
  rwa [natDegree_X_pow_add_C] at hd

end RSFBase

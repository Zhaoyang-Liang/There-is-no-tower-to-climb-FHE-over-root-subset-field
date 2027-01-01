import Artifact.Support.RootSubsetFields.Ambient
import Artifact.Article.Fields.BaseChange

/-! # Galois extensions of totally real fields containing a root-subset field -/

namespace RSF

open Polynomial RootSubsetFields IntermediateField
open scoped Classical

variable {m : ℕ} (hm : 6 ≤ m) (hev : Even m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ)
    (T : Finset (Roots (trinomial m))) (hpos : 1 ≤ T.card) (hlt : T.card < m)

include hm hev hpos hlt in
/-- Every normal extension of a totally real number field containing the
root-subset field also contains the entire splitting field. -/
theorem splittingField_le_of_totallyReal (F E : IntermediateField ℚ ℂ) (hFE : F ≤ E)
    [FiniteDimensional ℚ F] [NumberField.IsTotallyReal F] [Normal F (extendScalars hFE)]
    (hsub : (rootField (trinomial m) T).map j ≤ E) :
    j.fieldRange ≤ E := by
  have hm₂ : 2 ≤ m := by omega
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm₂).separable
  have hA := alternating_le_trinomial_baseGroup hm hev j F (Or.inr inferInstance)
  have hsize : Nat.card (Roots p) = m := root_count hm₂
  exact fieldRange_le_of_normal (action p) (acts p) (distinct p) (action_injective p)
    j F (extendScalars hFE) T hpos (by omega) (by omega) hA hsub

include hm hev in
/-- The degree of the embedded splitting field is the order of the full symmetric group. -/
theorem splittingField_degree : Module.finrank ℚ j.fieldRange = m.factorial := by
  have hm₂ : 2 ≤ m := by omega
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm₂).separable
  rw [← j.equivFieldRange.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr (trinomialGalEquiv hm₂ hev).toEquiv).trans
    (Nat.card_perm.trans (congrArg Nat.factorial (root_count hm₂)))

include hm hev hpos hlt in
/-- The least absolute degree is m!, attained by the splitting field itself over ℚ. -/
theorem least_galois_ambient_degree :
    IsLeast {d : ℕ | ∃ (F E : IntermediateField ℚ ℂ) (hFE : F ≤ E),
      FiniteDimensional ℚ F ∧ FiniteDimensional ℚ E ∧ NumberField.IsTotallyReal F ∧
      IsGalois F (extendScalars hFE) ∧ (rootField (trinomial m) T).map j ≤ E ∧
      Module.finrank ℚ E = d} m.factorial := by
  have hm₂ : 2 ≤ m := by omega
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm₂).separable
  have hd := splittingField_degree hm hev j
  constructor
  · have hbot : (⊥ : IntermediateField ℚ ℂ) ≤ j.fieldRange := bot_le
    refine ⟨⊥, j.fieldRange, hbot, inferInstance, ?_, inferInstance, ?_, ?_, hd⟩
    · exact j.equivFieldRange.toLinearEquiv.finiteDimensional
    · have : IsGalois ℚ (extendScalars hbot) := IsGalois.of_algEquiv j.equivFieldRange
      exact IsGalois.tower_top_of_isGalois ℚ _ _
    · rw [AlgHom.fieldRange_eq_map]
      exact IntermediateField.map_mono j le_top
  · rintro _ ⟨F, E, hFE, hF, hE, hr, hgal, hsub, rfl⟩
    rw [← hd]
    exact IntermediateField.finrank_le_of_le_right
      (splittingField_le_of_totallyReal hm hev j T hpos hlt F E hFE hsub)

end RSF

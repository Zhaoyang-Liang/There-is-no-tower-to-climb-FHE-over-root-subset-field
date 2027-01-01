import Artifact.Support.RootSubsetFields.BaseChangeSpecial
import Artifact.Article.Fields.RootConjugation

/-! # Degree of trinomial root-subset fields after base change -/

namespace RSF

open Polynomial RootSubsetFields RSFBase
open scoped Classical ComplexConjugate

variable {m : ℕ} (hm : 6 ≤ m) (hev : Even m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) (F : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F]

include hm hev in
/-- The alternating group survives base change to any abelian or totally real
number field. The action of complex conjugation moves every root. -/
theorem alternating_le_trinomial_baseGroup
    (hF : IsAbelianGalois ℚ F ∨ NumberField.IsTotallyReal F) :
    alternatingGroup (Roots (trinomial m)) ≤ baseGroup (action (trinomial m)) j F := by
  have hm₂ : 2 ≤ m := by omega
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm₂).separable
  have h5 : 5 ≤ Nat.card (Roots p) := by rw [root_count hm₂]; omega
  have hfull := trinomial_full_action hm₂ hev
  rcases hF with hab | hreal
  · have : @IsAbelianGalois ℚ F _ _ F.algebra' := by
      rw [Subsingleton.elim (F.algebra' : Algebra ℚ F) (inferInstance : Algebra ℚ F)]
      exact hab
    exact alternating_le_baseGroup_of_abelian (action p) hfull j F h5
  · apply alternating_le_baseGroup_of_totallyReal (action p) (acts p) hfull j F h5
    obtain ⟨c, _, hc, hconj⟩ := rootConjugation hm₂ hev j
    obtain ⟨i⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (Roots p) by omega)).1
    refine ⟨i, ?_⟩
    rw [hconj]
    exact fun h => hc i (distinct p (j.injective h))

include hm hev in
/-- Degree after base change (L29). The image is identified with the action of
Gal(ΩF/F) by `RootSubsetFields.relativeAction_range`. No size restriction on T is needed. -/
theorem degree_after_baseChange (T : Finset (Roots (trinomial m)))
    (hF : alternatingGroup (Roots (trinomial m)) ≤ baseGroup (action (trinomial m)) j F ∨
      IsAbelianGalois ℚ F ∨ NumberField.IsTotallyReal F) :
    compositumDegree F ((rootField (trinomial m) T).map j) = m.choose T.card := by
  have hm₂ : 2 ≤ m := by omega
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm₂).separable
  have hA := hF.elim id (alternating_le_trinomial_baseGroup hm hev j F)
  have h3 : 3 ≤ Nat.card (Roots p) := by rw [root_count hm₂]; omega
  exact (baseChange_degree_of_alternating (action p) (acts p) (distinct p) j F T h3 hA).trans
    (congrArg (fun n => Nat.choose n T.card) (root_count hm₂))

end RSF

import Artifact.Support.RootSubsetFields.Intersection
import Artifact.Support.Combinatorics.Involution
import Artifact.Support.RootSubsetFields.Conjugation
import Artifact.Article.Fields.RootConjugation

/-! # The intersection with the conjugate field -/

namespace RSF
open Polynomial RootSubsetFields NumberField

/-- The conclusion holds for every reference subset of odd size below half
the number of roots and for each embedding of the splitting field. -/
theorem conjugateFieldIntersection {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hodd : Odd T.card) (hsmall : 2 * T.card < m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let K := (rootField (trinomial m) T).map j
    K ≠ K.map (starRingEnd ℂ).toRatAlgHom ∧
    K ⊓ K.map (starRingEnd ℂ).toRatAlgHom = ⊥ ∧
    K ⊓ Complex.ofRealHom.toRatAlgHom.fieldRange = ⊥ ∧
    ∀ (L : Type*) [Field L] [NumberField L] [IsCMField L],
      IsEmpty (rootField (trinomial m) T →ₐ[ℚ] L) := by
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  obtain ⟨c, hinv, hfree, hc⟩ := rootConjugation hm hev j
  have hs : 2 * T.card < Nat.card (Roots p) := by rw [root_count hm]; exact hsmall
  exact intersection_with_conjugate (action p) (acts p) (distinct p) (trinomial_full_action hm hev) j
    (Finset.card_map _).symm hs (RSFBase.map_ne_of_odd c hinv hfree T hodd).symm
    (map_conj_subsetField (root p) j c hc T)

end RSF

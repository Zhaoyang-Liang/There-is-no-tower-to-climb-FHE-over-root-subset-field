import Artifact.Support.RootSubsetFields.Complement
import Artifact.Article.Fields.Fields

namespace RSF
open RootSubsetFields
open scoped Classical

/-- At the middle level, each elementary symmetric generator is carried to
the corresponding generator of the complementary block. -/
theorem complement_automorphism {m : ℕ} (hm : 2 ≤ m)
    (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hhalf : 2 * T.card = m) :
    let p := trinomial m
    ∃ σ : rootField p T ≃ₐ[ℚ] rootField p T,
      σ ≠ 1 ∧ ∀ j, (σ (subsetESymmIn ℚ (root p) T j) : p.SplittingField) =
        subsetESymm (root p) Tᶜ j := by
  intro p
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  have hc : 2 * T.card = Nat.card (Roots p) := hhalf.trans (root_count hm).symm
  exact exists_complement_automorphism (action p) (acts p) (distinct p) (trinomial_full_action hm hev) T (by omega) hc

end RSF

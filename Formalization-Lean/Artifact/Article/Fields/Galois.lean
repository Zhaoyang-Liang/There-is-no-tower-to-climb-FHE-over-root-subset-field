import Artifact.Support.NumberTheory.Morse
import Artifact.Support.Polynomial.RootCollisions
import Artifact.Support.RootSubsetFields.Rational
import Artifact.Article.Fields.Trinomial

/-! # The full symmetric Galois action of the even-degree trinomial

The proof uses the finite-prime collision criterion instead of assuming a
separate theorem about the Galois groups of trinomials.
-/

namespace RSF
open Polynomial RootSubsetFields

theorem trinomial_full_action {m : ℕ} (hm : 2 ≤ m) (hev : Even m) :
    Function.Surjective (action (trinomial m)) := by
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  let _ : NumberField p.SplittingField := NumberField.mk
  exact RSFBase.full_action_of_morse (K := p.SplittingField)
    (intTrinomial_monic hm) (intTrinomial_map m) (trinomial_irreducible hm)
    (Polynomial.SplittingField.splits p) (RSFBase.trinomial_morse hm hev)

/-- Both conclusions for every even degree at least two, in the natural action on roots. -/
theorem trinomial_galois {m : ℕ} (hm : 2 ≤ m) (hev : Even m) :
    Irreducible (trinomial m) ∧ Function.Surjective (action (trinomial m)) :=
  ⟨trinomial_irreducible hm, trinomial_full_action hm hev⟩

/-- The isomorphism is given by the natural permutation action, with no choice of numbering. -/
noncomputable def trinomialGalEquiv {m : ℕ} (hm : 2 ≤ m) (hev : Even m) :
    (trinomial m).Gal ≃* Equiv.Perm (Roots (trinomial m)) :=
  MulEquiv.ofBijective (action _) ⟨action_injective _, trinomial_full_action hm hev⟩

end RSF

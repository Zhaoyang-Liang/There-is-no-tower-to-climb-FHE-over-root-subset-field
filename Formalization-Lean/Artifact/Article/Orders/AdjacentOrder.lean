import Artifact.Article.Fields.Fields
import Artifact.Support.RootSubsetFields.AdjacentOrder

/-! # The coefficient order for a single replacement -/

namespace RSF

open Polynomial RootSubsetFields
open scoped Classical

variable {m : ℕ} (hm : 2 ≤ m)

include hm in
theorem intTrinomial_all_roots :
    (intTrinomial m).map (algebraMap ℤ (trinomial m).SplittingField) =
      subsetPoly (root (trinomial m)) Finset.univ := by
  have hp : (trinomial m).Monic := by
    rw [← intTrinomial_map m]
    exact (intTrinomial_monic hm).map _
  rw [subsetPoly_all_roots hp (trinomial_irreducible hm).separable,
    IsScalarTower.algebraMap_eq ℤ ℚ (trinomial m).SplittingField, ← Polynomial.map_map,
    intTrinomial_map]

include hm in
/-- The two monic factors give a presentation by evaluation at the actual roots.
Its image is an order of rank (m choose k) k (m-k) in the adjacent compositum. -/
theorem singleReplacement_order (hev : Even m) (T : Finset (Roots (trinomial m)))
    {a b : Roots (trinomial m)} (ha : a ∈ T) (hb : b ∉ T) :
    HasAdjacentOrderPresentation (root (trinomial m)) T a b (intTrinomial m) m := by
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  have h := adjacentOrderPresentation (action p) (acts p) (distinct p)
    (trinomial_full_action hm hev) (intTrinomial_all_roots hm) (intTrinomial_monic hm) ha hb
  rw [root_count hm] at h
  exact h

end RSF

import Artifact.Support.Combinatorics.SingleReplacement
import Artifact.Support.RootSubsetFields.Integrality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The actual orbit of a subset for a separable rational polynomial -/

noncomputable section
namespace RSF
open Polynomial RootSubsetFields
open scoped Classical

/-- No assumption of transitivity on all k-subsets is necessary. -/
theorem orbitEmbeddings (p : ℚ[X]) (hsep : p.Separable)
    (T : Finset (Roots p)) (j : p.SplittingField →ₐ[ℚ] ℂ) :
    rootField p T = IntermediateField.fixedField (rootStabilizer (action p) T) ∧
    Module.finrank ℚ (rootField p T) = Nat.card (subsetOrbit (action p) T) ∧
    ∃ e : subsetOrbit (action p) T ≃ (rootField p T →ₐ[ℚ] ℂ),
      ∀ U, (∀ n, e U (subsetESymmIn ℚ (root p) T n) = j (subsetESymm (root p) U.val.val n)) ∧
        (e U).fieldRange = (rootField p U.val.val).map j := by
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField := IsGalois.of_separable_splitting_field hsep
  obtain ⟨e, he⟩ := embeddings_by_orbit (action p) (acts p) (distinct p) T j
  exact ⟨fixed_field p hsep T, subsetField_degree_orbit (action p) (acts p) (distinct p) T,
    e, fun U =>
      ⟨map_subsetESymmIn (root p) T U.val.property (e U) j (he U).1, (he U).2⟩⟩

/-- The orbit contains all k-subsets exactly when it is closed under single replacements. -/
theorem orbit_full_iff_replacements (p : ℚ[X]) (T : Finset (Roots p)) :
    subsetOrbit (action p) T = Set.univ ↔
      RSFBase.ClosedUnderReplacement (subsetOrbit (action p) T) := by
  apply RSFBase.eq_univ_iff_replacement
  exact subsetOrbit_nonempty (action p) T

/-- For a monic integer polynomial the order has finite index in the ring of integers. -/
theorem coefficientOrder (p : ℤ[X]) (hp : p.Monic)
    (T : Finset (Roots (p.map (Int.castRingHom ℚ)))) :
    RSFBase.IsOrderIn (coefficientRing (root (p.map (Int.castRingHom ℚ))) T) :=
  coefficientRing_isOrder_of_monic hp T

end RSF

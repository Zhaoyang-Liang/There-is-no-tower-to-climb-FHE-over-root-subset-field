import Artifact.Support.LinearAlgebra.GridInterpolation
import Artifact.Support.Combinatorics.ReplacementDistance
import Artifact.Support.RootSubsetFields.WeightedNeighborTrace

/-! # Interpolation of neighbor weights and conjugation on coefficient slots -/

noncomputable section
namespace RootSubsetFields
open RSFBase Matrix Set
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {m k : ℕ}
  (hm : Fintype.card I = m) (α : I → ℂ)
  (A : Matrix (powersetCard I k) (powersetCard I k) ℂ)

omit [Fintype I] [DecidableEq I] in
private def gridIn (T : powersetCard I k) : Fin k ≃ T.val :=
  (Finset.equivFinOfCardEq T.property).symm

private def gridOut (T : powersetCard I k) : Fin (m - k) ≃ (T.valᶜ : Finset I) :=
  (Finset.equivFinOfCardEq (by rw [Finset.card_compl, hm, powersetCard.card_eq])).symm

/-- The coefficients for a row are W_in⁻¹ A_T (W_out⁻¹)ᵀ. Indexing the selected
and unselected roots in a different order gives the same unique polynomial. -/
def neighborWeightCoeffs (T : powersetCard I k) : Matrix (Fin k) (Fin (m - k)) ℂ :=
  gridInterpolate (fun i => α (gridIn T i)) (fun j => α (gridOut hm T j))
    (Matrix.of fun i j => A T (neighborSubset T (gridIn T i, gridOut hm T j)))

theorem neighborWeightCoeffs_eval (hα : Function.Injective α)
    (T : powersetCard I k) (p : NeighborPair T) :
    gridValue (neighborWeightCoeffs hm α A T) (α p.1) (α p.2) = A T (neighborSubset T p) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨a, rfl⟩ := (gridIn T).surjective i
  obtain ⟨b, rfl⟩ := (gridOut hm T).surjective j
  exact gridValue_interpolate (hα.comp (Subtype.val_injective.comp (gridIn T).injective))
    (hα.comp (Subtype.val_injective.comp (gridOut hm T).injective)) _ a b

theorem neighborWeightCoeffs_unique (hα : Function.Injective α)
    (T : powersetCard I k) (C : Matrix (Fin k) (Fin (m - k)) ℂ)
    (h : ∀ p : NeighborPair T, gridValue C (α p.1) (α p.2) = A T (neighborSubset T p)) :
    C = neighborWeightCoeffs hm α A T :=
  gridInterpolate_unique (hα.comp (Subtype.val_injective.comp (gridIn T).injective))
    (hα.comp (Subtype.val_injective.comp (gridOut hm T).injective)) _ C
    (fun i j => h (gridIn T i, gridOut hm T j))

/-- Relabel both roots of a directed replacement. -/
def neighborPairMap (c : Equiv.Perm I) (T : powersetCard I k) (p : NeighborPair T) :
    NeighborPair (subsetConjugation k c T) :=
  (⟨c p.1, Finset.mem_map.mpr ⟨_, p.1.property, rfl⟩⟩,
    ⟨c p.2, Finset.mem_compl.mpr fun h =>
      (Finset.mem_compl.mp p.2.property) ((Finset.mem_map' c.toEmbedding).mp h)⟩)

theorem neighborSubset_map (c : Equiv.Perm I) (T : powersetCard I k) (p : NeighborPair T) :
    neighborSubset (subsetConjugation k c T) (neighborPairMap c T p) =
      subsetConjugation k c (neighborSubset T p) := by
  apply Subtype.ext
  change insert (c p.2) ((T.val.map c.toEmbedding).erase (c p.1)) =
    (insert p.2.val (T.val.erase p.1.val)).map c.toEmbedding
  rw [Finset.map_insert, Finset.map_erase]
  rfl

/-- Every monomial gives one conjugate-compatible vector of weight slots.
No agreement between the two enumerations of conjugate rows is assumed. -/
theorem conjVector_neighborWeightCoeffs (hα : Function.Injective α)
    (c : Equiv.Perm I) (hc : ConjVector c α) (hA : ConjMatrix (subsetConjugation k c) A)
    (a : Fin k) (b : Fin (m - k)) :
    ConjVector (subsetConjugation k c) (fun T => neighborWeightCoeffs hm α A T a b) := by
  intro T
  let U := subsetConjugation k c T
  have he : (neighborWeightCoeffs hm α A U).map (starRingEnd ℂ) =
      neighborWeightCoeffs hm α A T := by
    apply neighborWeightCoeffs_unique hm α A hα
    intro p
    have h := neighborWeightCoeffs_eval hm α A hα U (neighborPairMap c T p)
    change gridValue (neighborWeightCoeffs hm α A U) (α (c p.1)) (α (c p.2)) =
      A U (neighborSubset U (neighborPairMap c T p)) at h
    unfold U at h
    rw [neighborSubset_map, ← hc p.1, ← hc p.2, ← hA T (neighborSubset T p)] at h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_gridValue, starRingEnd_self_apply] at h'
    exact h'
  change conj (neighborWeightCoeffs hm α A T a b) = neighborWeightCoeffs hm α A U a b
  rw [← he, Matrix.map_apply, starRingEnd_self_apply]

end RootSubsetFields

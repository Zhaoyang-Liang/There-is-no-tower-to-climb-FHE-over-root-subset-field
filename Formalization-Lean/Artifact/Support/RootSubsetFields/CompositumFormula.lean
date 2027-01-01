import Artifact.Support.RootSubsetFields.Compositum
import Artifact.Support.RootSubsetFields.Adjacent
import Artifact.Support.Combinatorics.StabilizerOrbit

/-! # Compositum degrees for equal-size subsets and single replacements -/

namespace RootSubsetFields

open RSFBase IntermediateField

variable {ι F E : Type*} [DecidableEq ι] [Finite ι] [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    {α : ι → E} (ρ : (E ≃ₐ[F] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[F] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)

include hact hinj hfull

/-- The exact relative degree depends only on the number of replacements. -/
theorem compositumDegree_eq_choose (T U : Finset ι) (hc : T.card = U.card) :
    compositumDegree (subsetField F α T) (subsetField F α U) =
      T.card.choose (T \ U).card * (Nat.card ι - T.card).choose (T \ U).card := by
  rw [compositumDegree_eq_orbit ρ hact hinj hfull, stabilizer_orbit_card T U hc]

/-- Replacing i in T by j gives the same relative degree over either of
the two root-subset fields, with the compositum written as K(αᵢ, αⱼ). -/
theorem relfinrank_neighbor {T : Finset ι} {i j : ι} (hi : i ∈ T) (hj : j ∉ T) :
    let K := subsetField F α T
    let K' := subsetField F α (insert j (T.erase i))
    let L := K ⊔ IntermediateField.adjoin F {α i, α j}
    L = K ⊔ K' ∧ K.relfinrank L = T.card * (Nat.card ι - T.card) ∧
      K'.relfinrank L = T.card * (Nat.card ι - T.card) := by
  dsimp only
  rw [← sup_neighbor_eq_adjoin_pair ρ hact hinj hi hj]
  refine ⟨rfl, ?_, ?_⟩
  · exact (compositumDegree_eq_choose ρ hact hinj hfull _ _
      (neighbor_card hi hj).symm).trans (by rw [sdiff_neighbor hi hj, Finset.card_singleton,
        Nat.choose_one_right, Nat.choose_one_right])
  · rw [sup_comm]
    exact (compositumDegree_eq_choose ρ hact hinj hfull _ _
      (neighbor_card hi hj)).trans (by rw [Finset.card_sdiff_comm (neighbor_card hi hj),
        sdiff_neighbor hi hj, neighbor_card hi hj, Finset.card_singleton, Nat.choose_one_right,
        Nat.choose_one_right])

end RootSubsetFields

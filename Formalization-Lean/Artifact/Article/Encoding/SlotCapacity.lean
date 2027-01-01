import Artifact.Article.Encoding.Slots
import Artifact.Support.Combinatorics.SlotCapacity
import Artifact.Support.Combinatorics.EligibleSlots
import Artifact.Support.LinearAlgebra.SlotMaps

/-! # Simultaneous conjugation counts and sharp real-linear slot capacities -/

noncomputable section
namespace RSF
open RSFBase Set

variable {ι : Type*} {m k j : ℕ} (g : Fin m ≃ ι) (c : Equiv.Perm ι)
    (hinv : Function.Involutive c) (hfree : ∀ i, c i ≠ i)

include hinv in
theorem slotReps_cover (T : powersetCard ι k) :
    T ∈ slotReps g c k ∨ subsetConjugation k c T ∈ slotReps g c k := by
  let C := subsetConjugation k c
  change sortedIndices g T ≤ sortedIndices g (C T) ∨
    sortedIndices g (C T) ≤ sortedIndices g (C (C T))
  rw [show C (C T) = T from subsetConjugation_involutive k c hinv T]
  exact le_total _ _

include hinv in
theorem slotReps_unique (T : powersetCard ι k) (ht : T ∈ slotReps g c k)
    (hu : subsetConjugation k c T ∈ slotReps g c k) : subsetConjugation k c T = T := by
  let C := subsetConjugation k c
  change sortedIndices g (C T) ≤ sortedIndices g (C (C T)) at hu
  rw [show C (C T) = T from subsetConjugation_involutive k c hinv T] at hu
  exact sortedIndices_injective g (le_antisymm hu ht)

variable [Fintype ι] [DecidableEq ι]

include hinv hfree in
/-- The eligible representatives include the fixed real slots at even levels. -/
theorem conjugatable_slot_count (k r : ℕ) :
    (eligibleSlots c (slotReps g c k) r).ncard = eligibleSlotCount (m / 2) k r := by
  have hm : Nat.card ι = m := (Nat.card_congr g.symm).trans (Nat.card_fin m)
  rw [ncard_eligibleSlots c hinv hfree (slotReps_cover g c hinv) (slotReps_unique g c hinv), hm]

/-- Slot counts attained by simultaneous conjugation within r layers. -/
def conjugationSlotSizes (k r : ℕ) : Set ℕ :=
  {s | ∃ D ⊆ slotReps g c k,
    SlotConjugationDepthLE (subsetConjugation k c) replacementDistance r D ∧ D.ncard = s}

include hinv hfree in
theorem conjugation_slot_capacity (k r : ℕ) :
    IsGreatest (conjugationSlotSizes g c k r) (eligibleSlotCount (m / 2) k r) := by
  let E := eligibleSlots c (slotReps g c k) r
  have hE : E.ncard = eligibleSlotCount (m / 2) k r :=
    conjugatable_slot_count g c hinv hfree k r
  have hg := replacementDistance_geometry k c hinv
  refine ⟨⟨E, fun _ h => h.1, (slotConjugation_iff hg E r).mpr fun _ h => h.2, hE⟩, ?_⟩
  rintro _ ⟨D, hD, hd, rfl⟩
  have hsub : D ⊆ E := fun i hi => ⟨hD hi, (slotConjugation_iff hg D r).mp hd i hi⟩
  exact (Set.ncard_le_ncard hsub).trans_eq hE

/-- Slot counts attained when every real-linear map on the selection is required. -/
def universalSlotSizes (k r : ℕ) : Set ℕ :=
  {s | ∃ D ⊆ slotReps g c k,
    (∀ F : selectedSlots (subsetConjugation k c) D →ₗ[ℝ] selectedSlots (subsetConjugation k c) D,
      SlotMapDepthLE (subsetConjugation k c) replacementDistance r D F) ∧ D.ncard = s}

include hinv in
theorem universalSlotSizes_eq (k r : ℕ) :
    universalSlotSizes g c k r = slotSizes c (slotReps g c k) r := by
  unfold universalSlotSizes slotSizes completedDiameterLE
  simp only [allSlotMaps_iff (replacementDistance_geometry k c hinv)]

include hinv hfree in
/-- Both maxima are attained by actual selections from the paper's slot order. -/
theorem universal_slot_capacity (hk : min k (m - k) = 2 * j + 1) :
    IsGreatest (universalSlotSizes g c k 1) (m / 2 - j) ∧
      IsGreatest (universalSlotSizes g c k 2) (m / 2) := by
  have hm : Fintype.card ι = m := (Fintype.card_congr g.symm).trans (Fintype.card_fin m)
  have hodd : Odd k := by
    obtain ⟨e, _⟩ := pairs_of_involution c hinv hfree
    have he := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.card_eq_fintype_card, hm] at he
    rw [Nat.odd_iff]
    omega
  rw [universalSlotSizes_eq g c hinv, universalSlotSizes_eq g c hinv]
  have h := odd_slot_capacity (j := j) c hinv hfree (by rwa [hm])
    (slotReps_iff g c hinv hfree hodd)
  rwa [hm] at h

open RootSubsetFields
open scoped Classical

/-- The same angular numbering and embedding conjugation simultaneously give
the full eligible-slot formula and both maximum capacities. -/
theorem trinomial_slot_capacity (hm : 2 ≤ m) (hev : Even m) (T : Finset (Roots (trinomial m)))
    (f : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    ∃ (g : Fin m ≃ Roots p) (c : Equiv.Perm (Roots p))
        (e : powersetCard (Roots p) T.card ≃ (rootField p T →ₐ[ℚ] ℂ)),
      (∀ i, sectorCenter m (f (root p (g i))) = indexedCenter i ∧ c (g i) = g i.rev) ∧
      (∀ U, (starRingEnd ℂ).toRatAlgHom.comp (e U) = e (subsetConjugation T.card c U)) ∧
      (∀ r, IsGreatest (conjugationSlotSizes g c T.card r)
        (Nat.card (rootField p T →ₐ[ℚ] ℝ) +
          ∑ s ∈ Finset.Icc 1 (min r T.card) with s % 2 = T.card % 2,
            2 ^ (s - 1) * (m / 2).choose s * (m / 2 - s).choose ((T.card - s) / 2))) ∧
      ∀ j, min T.card (m - T.card) = 2 * j + 1 →
        IsGreatest (universalSlotSizes g c T.card 1) (m / 2 - j) ∧
        IsGreatest (universalSlotSizes g c T.card 2) (m / 2) := by
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev f
  obtain ⟨_, _, e, he⟩ := embeddings hm hev T f
  obtain ⟨c, hi, hf, hc, hec⟩ := embeddingConjugation hm hev T f e (fun U => (he U).1)
  refine ⟨g, c, e, fun i => ⟨(hg i).2, ?_⟩, fun U => (hec U).1, ?_,
    fun _ h => universal_slot_capacity g c hi hf h⟩
  · exact distinct _ (f.injective ((hc (g i)).symm.trans (hg i).1))
  · intro r
    rw [card_real_embeddings hm hev T]
    exact conjugation_slot_capacity g c hi hf T.card r

end RSF

import Artifact.Support.Combinatorics.ReplacementDistance
import Mathlib.Data.Finset.Sort

/-! # Completion by the smallest missing elements

The new elements form the initial segment of the ordered complement. In two
completions, only one of the two set differences can contain a newly added
element. This controls the distance after inserting alternative indices.
-/

namespace RSFBase.GridPacking
open Set

variable {m k r : ℕ}

section Ordered
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The first r missing elements in increasing order. -/
def padding (s : Finset ι) (hr : r ≤ sᶜ.card) : Finset ι :=
  Finset.univ.map ((Fin.castLEEmb hr).trans (sᶜ.orderEmbOfFin rfl).toEmbedding)

@[simp] theorem card_padding (s : Finset ι) (hr : r ≤ sᶜ.card) : (padding s hr).card = r := by
  rw [padding, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem padding_disjoint (s : Finset ι) (hr : r ≤ sᶜ.card) : Disjoint s (padding s hr) := by
  rw [Finset.disjoint_left]
  intro i hi hpad
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hpad
  exact (Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem rfl (Fin.castLE hr j))) hi

/-- Every padding element precedes every remaining missing element. -/
theorem padding_lt (s : Finset ι) (hr : r ≤ sᶜ.card) {x y : ι}
    (hx : x ∈ padding s hr) (hys : y ∉ s) (hy : y ∉ padding s hr) : x < y := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  have hmem : y ∈ Set.range (sᶜ.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_compl.mpr hys
  obtain ⟨j, rfl⟩ := hmem
  have hj : r ≤ j.val := by
    by_contra! hj
    exact hy (Finset.mem_map.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩)
  exact (sᶜ.orderEmbOfFin rfl).strictMono (show Fin.castLE hr i < j from i.isLt.trans_le hj)

end Ordered

private theorem room (hk : k ≤ m) (s : Finset (Fin m)) : k - s.card ≤ sᶜ.card := by
  rw [Finset.card_compl, Fintype.card_fin]
  exact Nat.sub_le_sub_right hk _

/-- Add the least missing indices up to size k. -/
def complete (hk : k ≤ m) (s : Finset (Fin m)) (hs : s.card ≤ k) :
    powersetCard (Fin m) k :=
  ⟨s ∪ padding s (room hk s), by
    change (s ∪ padding s (room hk s)).card = k
    rw [Finset.card_union_of_disjoint (padding_disjoint _ _), card_padding, Nat.add_sub_of_le hs]⟩

theorem subset_complete (hk : k ≤ m) (s : Finset (Fin m)) (hs : s.card ≤ k) :
    s ⊆ (complete hk s hs).val := Finset.subset_union_left

theorem added_lt_missing (hk : k ≤ m) {s : Finset (Fin m)} (hs : s.card ≤ k)
    {x y : Fin m} (hx : x ∈ (complete hk s hs).val) (hxs : x ∉ s)
    (hy : y ∉ (complete hk s hs).val) : x < y :=
  padding_lt s (room hk s) ((Finset.mem_union.mp hx).resolve_left hxs)
    (fun h => hy (Finset.mem_union_left _ h)) (fun h => hy (Finset.mem_union_right _ h))

/-- Completing two sets cannot increase the larger directed difference. -/
theorem replacementDistance_complete_le (hk : k ≤ m) {s t : Finset (Fin m)}
    (hs : s.card ≤ k) (ht : t.card ≤ k) :
    replacementDistance (complete hk s hs) (complete hk t ht) ≤
      max (s \ t).card (t \ s).card := by
  by_cases h : (complete hk s hs).val \ (complete hk t ht).val ⊆ s \ t
  · exact (Finset.card_le_card h).trans (le_max_left _ _)
  rw [replacementDistance_symm]
  refine le_trans (Finset.card_le_card ?_) (le_max_right _ _)
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp h
  obtain ⟨hxs, hxt⟩ := Finset.mem_sdiff.mp hx
  have hnx : x ∉ s := fun h => hx' (Finset.mem_sdiff.mpr
    ⟨h, fun h' => hxt (subset_complete hk t ht h')⟩)
  intro y hy
  obtain ⟨hyt, hys⟩ := Finset.mem_sdiff.mp hy
  refine Finset.mem_sdiff.mpr ⟨?_, fun h => hys (subset_complete hk s hs h)⟩
  by_contra hny
  exact (added_lt_missing hk hs hxs hnx hys).not_gt (added_lt_missing hk ht hyt hny hxt)

/-- Inserting either x or y into the same base gives equal or adjacent
completed subsets. The inserted index may already occur in the base. -/
theorem replacementDistance_complete_insert (hk : k ≤ m) (D : Finset (Fin m))
    (x y : Fin m) (hx : (insert x D).card ≤ k) (hy : (insert y D).card ≤ k) :
    replacementDistance (complete hk (insert x D) hx) (complete hk (insert y D) hy) ≤ 1 := by
  have hone (u v : Fin m) : (insert u D \ insert v D).card ≤ 1 := by
    rw [← Finset.card_singleton u]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp hu).resolve_right
      fun h => hv (Finset.mem_insert_of_mem h))
  exact (replacementDistance_complete_le hk hx hy).trans (max_le (hone x y) (hone y x))

end RSFBase.GridPacking

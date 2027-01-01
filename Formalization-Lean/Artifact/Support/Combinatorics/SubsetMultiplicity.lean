import Mathlib.Order.Hom.PowersetCard

/-! # Multiplicity of ordered pairs in subsets of fixed size -/

namespace RSFBase

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Fixing one index as selected and a distinct index as unselected leaves
exactly k-1 further indices to choose from the other labels. -/
theorem card_finset_mem_notMem (hk : 1 ≤ k) {i j : ι} (hij : i ≠ j) :
    ((Finset.univ.powersetCard k).filter (fun T : Finset ι => i ∈ T ∧ j ∉ T)).card =
      (Fintype.card ι - 2).choose (k - 1) := by
  have h : (Finset.univ.powersetCard k).filter (fun T : Finset ι => i ∈ T ∧ j ∉ T) =
      ((Finset.univ.erase j).powersetCard k).filter (fun T => ({i} : Finset ι) ⊆ T) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      Finset.subset_erase, Finset.singleton_subset_iff, true_and]
    exact ⟨fun h => ⟨⟨h.2.2, h.1⟩, h.2.1⟩, fun h => ⟨h.1.2, h.2, h.1.1⟩⟩
  rw [h, Finset.card_filter_powersetCard_subset _ _ _ (by simp [hij]) (by simpa using hk),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_singleton,
    Nat.sub_sub]

/-- The same count over the type of subsets of the prescribed size. -/
theorem card_powersetCard_mem_notMem (hk : 1 ≤ k) {i j : ι} (hij : i ≠ j) :
    (Finset.univ.filter (fun s : Set.powersetCard ι k => i ∈ s.val ∧ j ∉ s.val)).card =
      (Fintype.card ι - 2).choose (k - 1) := by
  rw [← card_finset_mem_notMem hk hij]
  refine Finset.card_bij (fun s _ => s.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr s.prop,
      (Finset.mem_filter.mp hs).2⟩
  · intro s hs
    obtain ⟨hc, h⟩ := Finset.mem_filter.mp hs
    exact ⟨⟨s, Finset.mem_powersetCard_univ.mp hc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

end RSFBase

import Artifact.Support.LinearAlgebra.LocalDepth
import Artifact.Support.Combinatorics.Involution

/-! # Distance on equal-size subsets under individual replacements -/

namespace RSFBase
open Set
variable {ι : Type*} {k : ℕ}

/-- The permutation of subsets induced by relabeling the underlying roots. -/
def subsetConjugation (k : ℕ) (c : Equiv.Perm ι) : Equiv.Perm (powersetCard ι k) where
  toFun := powersetCard.map k c.toEmbedding
  invFun := powersetCard.map k c.symm.toEmbedding
  left_inv T := by
    apply Subtype.ext
    rw [powersetCard.val_map, powersetCard.val_map, Finset.map_map]
    simp
  right_inv T := by
    apply Subtype.ext
    rw [powersetCard.val_map, powersetCard.val_map, Finset.map_map]
    simp

theorem subsetConjugation_apply (c : Equiv.Perm ι) (T : powersetCard ι k) :
    subsetConjugation k c T = powersetCard.map k c.toEmbedding T := rfl

theorem subsetConjugation_involutive (k : ℕ) (c : Equiv.Perm ι)
    (hc : Function.Involutive c) : Function.Involutive (subsetConjugation k c) :=
  subset_map_involutive c hc k

variable [DecidableEq ι]

/-- Number of elements to replace to turn one k-subset into another. -/
def replacementDistance (T S : powersetCard ι k) : ℕ := (T.val \ S.val).card

theorem replacementDistance_symm (T S : powersetCard ι k) :
    replacementDistance T S = replacementDistance S T :=
  Finset.card_sdiff_comm (by rw [powersetCard.card_eq, powersetCard.card_eq])

@[simp] theorem replacementDistance_eq_zero (T S : powersetCard ι k) :
    replacementDistance T S = 0 ↔ T = S := by
  rw [replacementDistance, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  constructor
  · exact fun h => Subtype.ext (Finset.eq_of_subset_of_card_le h (by simp))
  · rintro rfl
    exact Finset.Subset.refl _

theorem replacementDistance_triangle (T U S : powersetCard ι k) :
    replacementDistance T S ≤ replacementDistance T U + replacementDistance U S := by
  apply (Finset.card_le_card ?_).trans (Finset.card_union_le (T.val \ U.val) (U.val \ S.val))
  intro i hi
  obtain ⟨ht, hs⟩ := Finset.mem_sdiff.mp hi
  by_cases hu : i ∈ U.val
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hs⟩)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, hu⟩)

/-- Exchange an element outside the target for one missing from the target. -/
theorem replacementDistance_step (T S : powersetCard ι k) (h : 0 < replacementDistance T S) :
    ∃ U, replacementDistance T U = 1 ∧
      replacementDistance U S + 1 = replacementDistance T S := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp h
  have h' : 0 < replacementDistance S T := h.trans_eq (replacementDistance_symm T S)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp h'
  have hat := (Finset.mem_sdiff.mp ha).1
  obtain ⟨hbs, hbt⟩ := Finset.mem_sdiff.mp hb
  have hU : (insert b (T.val.erase a)).card = k := by
    rw [Finset.card_insert_of_notMem (fun hb' => hbt (Finset.mem_of_mem_erase hb')),
      Finset.card_erase_add_one hat, powersetCard.card_eq]
  refine ⟨⟨_, hU⟩, ?_, ?_⟩
  · change (T.val \ insert b (T.val.erase a)).card = 1
    rw [Finset.sdiff_insert, Finset.sdiff_erase_self hat]
    simp [show b ≠ a from fun he => hbt (he.symm ▸ hat)]
  · change (insert b (T.val.erase a) \ S.val).card + 1 = _
    rw [Finset.insert_sdiff_of_mem _ hbs, Finset.erase_sdiff_comm]
    exact Finset.card_erase_add_one ha

theorem replacementDistance_geometry (k : ℕ) (c : Equiv.Perm ι) (hc : Function.Involutive c) :
    LocalGeometry (subsetConjugation k c) replacementDistance where
  involutive := subsetConjugation_involutive k c hc
  invariant T S := by
    rw [replacementDistance, replacementDistance, subsetConjugation_apply,
      subsetConjugation_apply, powersetCard.val_map, powersetCard.val_map,
      ← Finset.map_sdiff, Finset.card_map]
  zero := replacementDistance_eq_zero
  symm := replacementDistance_symm
  triangle := replacementDistance_triangle
  step T S h := by
    obtain ⟨U, hu, he⟩ := replacementDistance_step T S h
    exact ⟨U, hu.le, he.le⟩

end RSFBase

import Mathlib.Data.Set.PowersetCard
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card

/-! # Three-element subsets preserved by a permutation -/

namespace RSFBase

open Finset
open scoped Classical

variable {ι : Type*}

/-- Each block contains k points, all of which represent the same block. -/
theorem card_image_blocks_le (s : Finset ι) (f : ι → Finset ι) {k : ℕ} (hk : 0 < k)
    (hf : ∀ i ∈ s, (f i).card = k ∧ ∀ j ∈ f i, j ∈ s ∧ f j = f i) :
    (s.image f).card ≤ s.card / k := by
  have h : Set.MapsTo f (↑s) (↑(s.image f)) := fun _ hi => mem_image_of_mem _ hi
  apply (Nat.le_div_iff_mul_le hk).mpr
  calc
    _ = ∑ _ ∈ s.image f, k := by simp
    _ ≤ ∑ t ∈ s.image f, (s.filter fun j => f j = t).card := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      rw [← (hf i hi).1]
      exact card_le_card fun j hj => mem_filter.mpr ((hf i hi).2 j hj)
    _ = s.card := (card_eq_sum_card_fiberwise h).symm

/-- A stable triple consists of three fixed points, a fixed point and a two-cycle,
or the points of a single three-cycle. -/
theorem stable_triple_cases (σ : Equiv.Perm ι) (s : Finset ι) (hcard : s.card = 3)
    (hs : s.map σ.toEmbedding = s) :
    (∀ a ∈ s, σ a = a) ∨
    (∃ x y, σ x = x ∧ (σ ^ 2) y = y ∧ σ y ≠ y ∧ s = {x, y, σ y}) ∨
    (∃ y, (σ ^ 3) y = y ∧ σ y ≠ y ∧ s = {y, σ y, σ (σ y)}) := by
  by_cases hfix : ∀ x ∈ s, σ x = x
  · exact Or.inl hfix
  right
  push Not at hfix
  obtain ⟨x, hx, hnx⟩ := hfix
  have hmem (a : ι) (ha : a ∈ s) : σ a ∈ s := hs ▸ mem_map_of_mem σ.toEmbedding ha
  have hσx := hmem x hx
  have hpair : ({x, σ x} : Finset ι).card = 2 := card_pair hnx.symm
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card (hpair.trans_lt (by omega : 2 < s.card))
  have heq : s = {z, x, σ x} := by
    apply (eq_of_subset_of_card_le _ _).symm
    · exact insert_subset hz (insert_subset hx (singleton_subset_iff.mpr hσx))
    · rw [card_insert_of_notMem hz', hpair, hcard]
  have h2 := hmem _ hσx
  have h3 := hmem _ hz
  rw [heq] at h2 h3
  simp only [mem_insert, mem_singleton] at h2 h3 hz'
  by_cases h : σ (σ x) = x
  · left
    have hzfix : σ z = z := by
      rcases h3 with hzfix | hzx | hzx
      · exact hzfix
      · exact (hz' (Or.inr (σ.injective (hzx.trans h.symm)))).elim
      · exact (hz' (Or.inl (σ.injective hzx))).elim
    exact ⟨z, x, hzfix, by rw [sq, Equiv.Perm.mul_apply, h], hnx, heq⟩
  · right
    have hxy : σ (σ x) = z := h2.resolve_right fun e =>
      e.elim h (fun hh => hnx (σ.injective hh))
    have hzx : σ z = x := by
      rcases h3 with hzz | hzx | hzx
      · exact (hz' (Or.inr (σ.injective (hzz.trans hxy.symm)))).elim
      · exact hzx
      · exact (hz' (Or.inl (σ.injective hzx))).elim
    refine ⟨x, ?_, hnx, ?_⟩
    · rw [pow_succ', sq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hxy, hzx]
    · rw [heq, hxy]
      ext i
      simp only [mem_insert, mem_singleton]
      tauto

/-- Counting the three possible cycle types of a stable triple. Points on
two- and three-cycles count their cycles twice and three times respectively. -/
theorem ncard_stable_triples_le [Finite ι] (σ : Equiv.Perm ι) :
    {T : Set.powersetCard ι 3 | T.val.map σ.toEmbedding = T.val}.ncard ≤
      (Set.ncard {i | σ i = i}).choose 3 +
      Set.ncard {i | σ i = i} * (Set.ncard {i | (σ ^ 2) i = i ∧ σ i ≠ i} / 2) +
      Set.ncard {i | (σ ^ 3) i = i ∧ σ i ≠ i} / 3 := by
  let S := (Set.toFinite {T : Set.powersetCard ι 3 | T.val.map σ.toEmbedding = T.val}).toFinset
  let F := (Set.toFinite {i | σ i = i}).toFinset
  let B := (Set.toFinite {i | (σ ^ 2) i = i ∧ σ i ≠ i}).toFinset
  let C := (Set.toFinite {i | (σ ^ 3) i = i ∧ σ i ≠ i}).toFinset
  let pair := fun i => ({i, σ i} : Finset ι)
  let triple := fun i => ({i, σ i, σ (σ i)} : Finset ι)
  let join := fun p : ι × Finset ι => insert p.1 p.2
  have hB : (B.image pair).card ≤ B.card / 2 := by
    apply card_image_blocks_le B pair (by decide : 0 < 2)
    intro i hi
    have h : σ (σ i) = i ∧ σ i ≠ i := by
      simpa only [B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, sq, Equiv.Perm.mul_apply] using hi
    refine ⟨card_pair h.2.symm, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨hi, rfl⟩
    rw [mem_singleton.mp hj]
    constructor
    · simpa only [B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, sq, Equiv.Perm.mul_apply, h.1]
        using And.intro (rfl : σ i = σ i) h.2.symm
    · simp only [pair, h.1, pair_comm]
  have hC : (C.image triple).card ≤ C.card / 3 := by
    apply card_image_blocks_le C triple (by decide : 0 < 3)
    have hmem (i : ι) : i ∈ C ↔ σ (σ (σ i)) = i ∧ σ i ≠ i := by
      simp only [C, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, pow_succ' σ 2, sq,
        Equiv.Perm.mul_apply]
    have hstep (i : ι) (hi : i ∈ C) : σ i ∈ C ∧ triple (σ i) = triple i := by
      obtain ⟨h, hn⟩ := (hmem i).mp hi
      refine ⟨(hmem _).mpr ⟨congrArg σ h, fun e => hn (σ.injective e)⟩, ?_⟩
      ext j
      simp only [triple, h, mem_insert, mem_singleton]
      tauto
    intro i hi
    obtain ⟨h, hn⟩ := (hmem i).mp hi
    have hne : σ (σ i) ≠ i := fun e => hn ((congrArg σ e).symm.trans h)
    have hne' : σ (σ i) ≠ σ i := fun e => hn (σ.injective e)
    refine ⟨card_eq_three.mpr ⟨i, σ i, σ (σ i), hn.symm, hne.symm, hne'.symm, rfl⟩, ?_⟩
    intro j hj
    simp only [triple, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨hi, rfl⟩
    · exact hstep i hi
    · obtain ⟨hi', he⟩ := hstep i hi
      obtain ⟨hi'', he'⟩ := hstep _ hi'
      exact ⟨hi'', he'.trans he⟩
  have hcover : S.image Subtype.val ⊆ F.powersetCard 3 ∪
      (F ×ˢ B.image pair).image join ∪ C.image triple := by
    intro t ht
    obtain ⟨T, hT, rfl⟩ := mem_image.mp ht
    have hs : T.val.map σ.toEmbedding = T.val := by
      simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hT
    rcases stable_triple_cases σ T.val T.prop hs with hall | ⟨x, y, hx, hy, hn, he⟩ |
      ⟨y, hy, hn, he⟩
    · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.mpr
        ⟨fun a ha => (Set.Finite.mem_toFinset _).mpr (hall a ha), T.prop⟩))
    · apply mem_union_left
      apply mem_union_right
      refine mem_image.mpr ⟨(x, pair y), mem_product.mpr ⟨?_, ?_⟩, he.symm⟩
      · exact (Set.Finite.mem_toFinset _).mpr hx
      · exact mem_image.mpr ⟨y, (Set.Finite.mem_toFinset _).mpr ⟨hy, hn⟩, rfl⟩
    · exact mem_union_right _ (mem_image.mpr
        ⟨y, (Set.Finite.mem_toFinset _).mpr ⟨hy, hn⟩, he.symm⟩)
  rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card,
    Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
  change S.card ≤ F.card.choose 3 + F.card * (B.card / 2) + C.card / 3
  rw [← card_image_of_injective S Subtype.val_injective]
  refine (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ hC))
  refine (card_union_le _ _).trans (Nat.add_le_add (card_powersetCard _ _).le ?_)
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul_left _ hB

end RSFBase

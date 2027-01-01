import Artifact.Support.Combinatorics.PairSlices
import Artifact.Support.Combinatorics.LayerFamily
import Artifact.Support.Combinatorics.ReplacementDistance

/-! # Odd subsets within two replacements of their conjugates -/

namespace RSFBase
open Finset
variable {ι α : Type*} [DecidableEq ι] {n j : ℕ} (e : Fin n × Bool ≃ ι)

/-- Both points of each pair in p and the b-oriented point of the extra pair. -/
def orientedSubset (p : Finset (Fin n)) (x : Fin n) (b : Bool) : Finset ι :=
  if b then mergeSlices e p (insert x p) else mergeSlices e (insert x p) p

omit [DecidableEq ι] in
theorem card_orientedSubset {p : Finset (Fin n)} {x : Fin n} (hx : x ∉ p) (b : Bool) :
    (orientedSubset e p x b).card = 2 * p.card + 1 := by
  cases b <;> simp [orientedSubset, card_insert_of_notMem hx] <;> omega

theorem orientedSubset_injective {p q : Finset (Fin n)} {x y : Fin n} {b d : Bool}
    (hx : x ∉ p) (hy : y ∉ q) (h : orientedSubset e p x b = orientedSubset e q y d) :
    p = q ∧ x = y ∧ b = d := by
  have h₀ := congrArg (fun T => pairSlice e T false) h
  have h₁ := congrArg (fun T => pairSlice e T true) h
  cases b <;> cases d <;> simp [orientedSubset] at h₀ h₁ ⊢
  · subst q
    have h' : x ∈ insert y p := h₀ ▸ mem_insert_self x p
    exact ⟨rfl, (mem_insert.mp h').resolve_right hx⟩
  · have h₂ := congrArg Finset.card h₀
    have h₃ := congrArg Finset.card h₁
    rw [card_insert_of_notMem hx] at h₂
    rw [card_insert_of_notMem hy] at h₃
    omega
  · have h₂ := congrArg Finset.card h₀
    have h₃ := congrArg Finset.card h₁
    rw [card_insert_of_notMem hy] at h₂
    rw [card_insert_of_notMem hx] at h₃
    omega
  · subst q
    have h' : x ∈ insert y p := h₁ ▸ mem_insert_self x p
    exact ⟨rfl, (mem_insert.mp h').resolve_right hx⟩

private theorem insert_of_card_sdiff {a b : Finset (Fin n)}
    (h₀ : (a \ b).card = 0) (h₁ : (b \ a).card = 1) :
    ∃ x, x ∉ a ∧ b = insert x a := by
  obtain ⟨x, hx⟩ := card_eq_one.mp h₁
  have hx' : x ∈ b \ a := by simp [hx]
  have h := sdiff_union_of_subset (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₀))
  rw [hx, singleton_union] at h
  exact ⟨x, (mem_sdiff.mp hx').2, h.symm⟩

variable (c : Equiv.Perm ι) (hinv : Function.Involutive c)
    (he : ∀ i, e (i, true) = c (e (i, false)))

include hinv he in
theorem map_orientedSubset (p : Finset (Fin n)) (x : Fin n) (b : Bool) :
    (orientedSubset e p x b).map c.toEmbedding = orientedSubset e p x (!b) := by
  apply pairSlice_ext e
  · rw [pairSlice_map e c hinv he]
    cases b <;> simp [orientedSubset]
  · rw [pairSlice_map e c hinv he]
    cases b <;> simp [orientedSubset]

include hinv he in
/-- For odd cardinality and distance at most two there is exactly one single pair. -/
theorem exists_orientedSubset {T : Finset ι} (hc : T.card = 2 * j + 1)
    (hd : (T \ T.map c.toEmbedding).card ≤ 2) :
    ∃ p x b, p.card = j ∧ x ∉ p ∧ T = orientedSubset e p x b := by
  let a := pairSlice e T false
  let b := pairSlice e T true
  have hab : a.card + b.card = 2 * j + 1 := (card_pairSlice e T).trans hc
  rw [card_sdiff_conj_pairSlice e c hinv he] at hd
  change (a \ b).card + (b \ a).card ≤ 2 at hd
  have h₁ := card_sdiff_add_card_inter a b
  have h₂ := card_sdiff_add_card_inter b a
  rw [inter_comm b a] at h₂
  have h : (a \ b).card = 0 ∧ (b \ a).card = 1 ∨
      (b \ a).card = 0 ∧ (a \ b).card = 1 := by omega
  have ht : T = mergeSlices e a b := (mergeSlices_pairSlice e T).symm
  rcases h with h | h
  · obtain ⟨x, hx, heq⟩ := insert_of_card_sdiff h.1 h.2
    exact ⟨a, x, true, by omega, hx, ht.trans (by rw [heq]; rfl)⟩
  · obtain ⟨x, hx, heq⟩ := insert_of_card_sdiff h.1 h.2
    exact ⟨b, x, false, by omega, hx, ht.trans (by rw [heq]; rfl)⟩

private theorem nested_sdiff (p q U V : Finset (Fin n)) (hp : p ⊆ U) (hq : q ⊆ V) :
    (p \ q).card + (U \ V).card ≤ (p \ V).card + (U \ q).card := by
  have h₁ := card_sdiff_add_card_inter (p \ q) V
  have h₂ := card_sdiff_add_card_inter (U \ q) V
  rw [sdiff_sdiff, sup_eq_right.mpr hq] at h₁ h₂
  have h₃ : ((p \ q) ∩ V).card ≤ ((U \ q) ∩ V).card :=
    card_le_card (inter_subset_inter (sdiff_subset_sdiff hp (Subset.refl _)) (Subset.refl _))
  omega

namespace LayerFamily
variable (F : LayerFamily α (Fin n) j)

/-- Each edge gives two orientations of one slot. -/
def oriented (i : α) (b : Bool) : Set.powersetCard ι (2 * j + 1) :=
  ⟨orientedSubset e (F.base i) (F.extra i) b,
    Set.powersetCard.mem_iff.mpr (by rw [card_orientedSubset e (F.outside i), F.card])⟩

omit [DecidableEq ι] in
@[simp] theorem oriented_val (i : α) (b : Bool) :
    (F.oriented e i b).val = orientedSubset e (F.base i) (F.extra i) b := rfl

theorem oriented_injective {i l : α} {b d : Bool} (h : F.oriented e i b = F.oriented e l d) :
    i = l ∧ b = d := by
  have heq := orientedSubset_injective e (F.outside i) (F.outside l) (congrArg Subtype.val h)
  exact ⟨F.inj (Prod.ext heq.1 heq.2.1), heq.2.2⟩

include hinv he in
theorem conj_oriented (i : α) (b : Bool) :
    subsetConjugation (2 * j + 1) c (F.oriented e i b) = F.oriented e i (!b) :=
  Subtype.ext (map_orientedSubset e c hinv he _ _ _)

/-- The maximum distance over orientations. -/
def farDistance (i l : α) : ℕ :=
  1 + (F.base i \ F.upper l).card + (F.base l \ F.upper i).card

theorem farDistance_eq (i l : α) : F.farDistance i l =
    (F.base i \ F.upper l).card + (F.upper i \ F.base l).card := by
  have h₁ := card_sdiff_add_card_inter (F.upper i) (F.base l)
  have h₂ := card_sdiff_add_card_inter (F.base l) (F.upper i)
  rw [inter_comm (F.base l)] at h₂
  rw [F.card_upper] at h₁
  rw [F.card] at h₂
  unfold farDistance
  omega

theorem distance_opposite (i l : α) (b : Bool) :
    replacementDistance (F.oriented e i b) (F.oriented e l (!b)) = F.farDistance i l := by
  rw [replacementDistance, card_sdiff_pairSlice e, farDistance_eq]
  cases b <;> simp [orientedSubset, upper, add_comm]

theorem distance_le_farDistance (i l : α) (b d : Bool) :
    replacementDistance (F.oriented e i b) (F.oriented e l d) ≤ F.farDistance i l := by
  by_cases h : d = !b
  · rw [h, distance_opposite]
  have h' : d = b := by cases b <;> cases d <;> simp_all
  rw [h', replacementDistance, card_sdiff_pairSlice e, farDistance_eq]
  have hle := nested_sdiff _ _ _ _ (F.base_subset i) (F.base_subset l)
  cases b <;> simpa only [oriented_val, orientedSubset, Bool.false_eq_true, ite_false,
    ite_true, pairSlice_merge_false, pairSlice_merge_true, upper, add_comm] using hle

theorem farDistance_le_one_iff (i l : α) :
    F.farDistance i l ≤ 1 ↔ F.base i ⊆ F.upper l ∧ F.base l ⊆ F.upper i := by
  rw [farDistance, ← sdiff_eq_empty_iff_subset, ← sdiff_eq_empty_iff_subset,
    ← card_eq_zero, ← card_eq_zero]
  omega

private theorem one_cross {i l : α} (h : F.base i ⊆ F.upper l) :
    (F.base l \ F.upper i).card ≤ 1 := by
  calc
    _ ≤ (F.base l \ F.base i).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl _) (F.base_subset i))
    _ = (F.base i \ F.base l).card := card_sdiff_comm (by rw [F.card, F.card])
    _ ≤ (F.upper l \ F.base l).card :=
      card_le_card (sdiff_subset_sdiff h (Subset.refl _))
    _ = 1 := by rw [card_sdiff_of_subset (F.base_subset l), F.card_upper, F.card]; omega

theorem farDistance_le_two_iff (i l : α) :
    F.farDistance i l ≤ 2 ↔ F.base i ⊆ F.upper l ∨ F.base l ⊆ F.upper i := by
  constructor
  · rw [farDistance, ← sdiff_eq_empty_iff_subset, ← sdiff_eq_empty_iff_subset,
      ← card_eq_zero, ← card_eq_zero]
    omega
  · unfold farDistance
    rintro (h | h)
    · rw [sdiff_eq_empty_iff_subset.mpr h, card_empty]
      have := F.one_cross h
      omega
    · rw [sdiff_eq_empty_iff_subset.mpr h, card_empty]
      have := F.one_cross h
      omega

end LayerFamily

end RSFBase

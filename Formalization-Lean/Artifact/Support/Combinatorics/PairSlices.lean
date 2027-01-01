import Artifact.Support.Combinatorics.Involution

/-! # Two slices of a subset under a free involution -/

namespace RSFBase
open Finset

variable {ι : Type*} [DecidableEq ι] {n j k : ℕ} (e : Fin n × Bool ≃ ι)

/-- Record which pairs contain their b-oriented element. -/
def pairSlice (T : Finset ι) (b : Bool) : Finset (Fin n) :=
  univ.filter fun i => e (i, b) ∈ T

/-- Assemble a subset from the two oriented slices. -/
def mergeSlices (a b : Finset (Fin n)) : Finset ι :=
  ((a ×ˢ {false}) ∪ (b ×ˢ {true})).map e.toEmbedding

@[simp] theorem mem_pairSlice (T : Finset ι) (i : Fin n) (b : Bool) :
    i ∈ pairSlice e T b ↔ e (i, b) ∈ T := by simp [pairSlice]

@[simp] theorem pairSlice_merge_false (a b : Finset (Fin n)) :
    pairSlice e (mergeSlices e a b) false = a := by
  ext
  simp [mergeSlices]

@[simp] theorem pairSlice_merge_true (a b : Finset (Fin n)) :
    pairSlice e (mergeSlices e a b) true = b := by
  ext
  simp [mergeSlices]

@[simp] theorem mergeSlices_pairSlice (T : Finset ι) :
    mergeSlices e (pairSlice e T false) (pairSlice e T true) = T := by
  ext x
  obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective x
  cases b <;> simp [mergeSlices]

theorem pairSlice_ext {T U : Finset ι} (ha : pairSlice e T false = pairSlice e U false)
    (hb : pairSlice e T true = pairSlice e U true) : T = U := by
  rw [← mergeSlices_pairSlice e T, ha, hb, mergeSlices_pairSlice]

omit [DecidableEq ι] in
@[simp] theorem card_mergeSlices (a b : Finset (Fin n)) :
    (mergeSlices e a b).card = a.card + b.card := by
  have h : Disjoint (a ×ˢ ({false} : Finset Bool)) (b ×ˢ ({true} : Finset Bool)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, b⟩
    simp
    grind
  rw [mergeSlices, card_map, card_union_of_disjoint h]
  simp

theorem card_pairSlice (T : Finset ι) :
    (pairSlice e T false).card + (pairSlice e T true).card = T.card := by
  rw [← card_mergeSlices e, mergeSlices_pairSlice]

theorem pairSlice_sdiff (T U : Finset ι) (b : Bool) :
    pairSlice e (T \ U) b = pairSlice e T b \ pairSlice e U b := by
  ext
  simp

theorem card_sdiff_pairSlice (T U : Finset ι) :
    (T \ U).card = (pairSlice e T false \ pairSlice e U false).card +
      (pairSlice e T true \ pairSlice e U true).card := by
  rw [← card_pairSlice e, pairSlice_sdiff, pairSlice_sdiff]

variable (c : Equiv.Perm ι) (hinv : Function.Involutive c)
    (he : ∀ i, e (i, true) = c (e (i, false)))

include hinv he in
@[simp] theorem pairSlice_map (T : Finset ι) (b : Bool) :
    pairSlice e (T.map c.toEmbedding) b = pairSlice e T (!b) := by
  ext i
  have h : e (i, b) = c.toEmbedding (e (i, !b)) := by
    cases b
    · rw [Bool.not_false, Equiv.toEmbedding_apply, he, hinv]
    · exact he _
  rw [mem_pairSlice, h, Finset.mem_map', mem_pairSlice]

include hinv he in
theorem card_sdiff_conj_pairSlice (T : Finset ι) :
    (T \ T.map c.toEmbedding).card =
      (pairSlice e T false \ pairSlice e T true).card +
      (pairSlice e T true \ pairSlice e T false).card := by
  rw [card_sdiff_pairSlice e, pairSlice_map e c hinv he, pairSlice_map e c hinv he]
  rfl

end RSFBase

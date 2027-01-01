import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.PowersetCard

/-!
# Adjacent layers of the Boolean lattice

A label consists of a j-set P together with one extra element x. Its upper
set is P ∪ {x}. If each pair of labels has a cross-inclusion in at least
one direction, the extra elements themselves distinguish the labels.
-/

namespace RSFBase

/-- A family of distinct edges between the j and j+1 layers. -/
structure LayerFamily (α ι : Type*) (j : ℕ) where
  base : α → Finset ι
  extra : α → ι
  card : ∀ i, (base i).card = j
  outside : ∀ i, extra i ∉ base i
  inj : Function.Injective fun i => (base i, extra i)

namespace LayerFamily
open Finset
variable {α ι : Type*} {j : ℕ} [DecidableEq ι] (F : LayerFamily α ι j)

/-- Upper endpoint of an edge. -/
def upper (i : α) : Finset ι := insert (F.extra i) (F.base i)

@[simp] theorem card_upper (i : α) : (F.upper i).card = j + 1 := by
  rw [upper, card_insert_of_notMem (F.outside i), F.card]

theorem base_subset (i : α) : F.base i ⊆ F.upper i := subset_insert _ _

@[simp] theorem mem_upper (i : α) : F.extra i ∈ F.upper i := mem_insert_self ..

private theorem eq_of_cross {i l : α} (h : F.base i ⊆ F.upper l)
    (he : F.extra i = F.extra l) : i = l := by
  have hb : F.base i ⊆ F.base l := by
    intro x hx
    rcases mem_insert.mp (h hx) with h' | h'
    · exact (F.outside i (by rwa [he, ← h'])).elim
    · exact h'
  exact F.inj (Prod.ext (eq_of_subset_of_card_le hb (by rw [F.card, F.card])) he)

/-- A common extra element and a single cross-inclusion force equality. -/
theorem extra_injective (h : ∀ i l, F.base i ⊆ F.upper l ∨ F.base l ⊆ F.upper i) :
    Function.Injective F.extra := by
  intro i l he
  rcases h i l with hl | hl
  · exact F.eq_of_cross hl he
  · exact (F.eq_of_cross hl he.symm).symm

/-- If all cross-inclusions hold, the edges share an endpoint. -/
theorem common_endpoint (h : ∀ i l, F.base i ⊆ F.upper l) :
    (∀ i l, F.base i = F.base l) ∨ (∀ i l, F.upper i = F.upper l) := by
  by_cases hb : ∀ i l, F.base i = F.base l
  · exact Or.inl hb
  push Not at hb
  obtain ⟨a, b, hne⟩ := hb
  have hlt : (F.base a).card < (F.base a ∪ F.base b).card := by
    apply card_lt_card
    refine ⟨subset_union_left, fun hs => hne ?_⟩
    exact (eq_of_subset_of_card_le (subset_union_right.trans hs)
      (by rw [F.card, F.card])).symm
  have hu (i) : F.base a ∪ F.base b = F.upper i := by
    refine eq_of_subset_of_card_le (union_subset (h a i) (h b i)) ?_
    rw [F.card_upper]
    rwa [F.card] at hlt
  exact Or.inr fun i l => (hu i).symm.trans (hu l)

section Bounds
variable [Fintype ι] [Fintype α]

/-- One cross-inclusion for each pair bounds the family by the ground-set size. -/
theorem card_le_of_cross (h : ∀ i l, F.base i ⊆ F.upper l ∨ F.base l ⊆ F.upper i) :
    Fintype.card α ≤ Fintype.card ι :=
  Fintype.card_le_of_injective _ (F.extra_injective h)

/-- Mutual cross-inclusions give the smaller sharp bound when j is in the lower half. -/
theorem card_le_of_all_cross (hj : 2 * j + 1 ≤ Fintype.card ι)
    (h : ∀ i l, F.base i ⊆ F.upper l) :
    Fintype.card α ≤ Fintype.card ι - j := by
  cases isEmpty_or_nonempty α with
  | inl he => simp
  | inr he =>
    obtain ⟨a⟩ := he
    have hinj := F.extra_injective fun i l => Or.inl (h i l)
    rcases F.common_endpoint h with hb | hu
    · rw [← F.card a, ← card_compl, ← card_univ]
      refine card_le_card_of_injOn F.extra ?_ hinj.injOn
      intro i _
      exact mem_compl.mpr (by rw [← hb i a]; exact F.outside i)
    · have h' : (univ : Finset α).card ≤ (F.upper a).card := by
        refine card_le_card_of_injOn F.extra ?_ hinj.injOn
        intro i _
        change F.extra i ∈ F.upper a
        rw [← hu i a]
        exact F.mem_upper i
      rw [card_univ, F.card_upper] at h'
      omega

end Bounds

section Star
variable [Fintype ι]

/-- Taking every extension of p gives the sharp family with all cross-inclusions. -/
def star (p : Finset ι) : LayerFamily ↥(pᶜ) ι p.card where
  base _ := p
  extra i := i.val
  card _ := rfl
  outside i := mem_compl.mp i.property
  inj := fun _ _ h => Subtype.ext (congrArg Prod.snd h)

theorem star_cross (p : Finset ι) (i l : ↥(pᶜ)) :
    (star p).base i ⊆ (star p).upper l := subset_insert _ _

theorem star_card (p : Finset ι) : Fintype.card ↥(pᶜ) = Fintype.card ι - p.card := by
  rw [Fintype.card_coe, card_compl]

end Star

/-- Adjoin to the star all other edges ending at one chosen extension. -/
def doubleStar (p : Finset ι) (y : ι) (hy : y ∉ p) : LayerFamily ι ι p.card where
  base x := if x ∈ p then (insert y p).erase x else p
  extra x := x
  card x := by
    split
    · next hx =>
      rw [card_erase_of_mem (mem_insert_of_mem hx), card_insert_of_notMem hy, Nat.add_sub_cancel]
    · rfl
  outside x := by split <;> simp_all
  inj := fun _ _ h => congrArg Prod.snd h

theorem doubleStar_cross (p : Finset ι) (y : ι) (hy : y ∉ p) (i l : ι) :
    (doubleStar p y hy).base i ⊆ (doubleStar p y hy).upper l ∨
      (doubleStar p y hy).base l ⊆ (doubleStar p y hy).upper i := by
  simp only [upper, doubleStar]
  by_cases hi : i ∈ p <;> by_cases hl : l ∈ p
  · rw [ite_eq_left hi, ite_eq_left hl, insert_erase (mem_insert_of_mem hl)]
    exact Or.inl (erase_subset _ _)
  · rw [ite_eq_left hi, ite_eq_right hl, insert_erase (mem_insert_of_mem hi)]
    exact Or.inr (subset_insert _ _)
  · rw [ite_eq_right hi, ite_eq_left hl, insert_erase (mem_insert_of_mem hl)]
    exact Or.inl (subset_insert _ _)
  · rw [ite_eq_right hi, ite_eq_right hl]
    exact Or.inl (subset_insert _ _)

end LayerFamily
end RSFBase

import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card

/-! # Counting finite sets through fibers of size at most two -/

namespace RSFBase

/-- Each image value accounts for one element, and only values satisfying P
can account for a second element. Surjectivity is not required. -/
theorem card_le_ncard_add_of_fibers {A B : Type*} [Finite A] {s : Set B} (hs : s.Finite)
    (P : B → Prop) (f : A → B) (hf : ∀ x, f x ∈ s)
    (h₂ : ∀ y ∈ s, {x | f x = y}.ncard ≤ 2)
    (h₁ : ∀ y ∈ s, ¬ P y → {x | f x = y}.ncard ≤ 1) :
    Nat.card A ≤ s.ncard + {y ∈ s | P y}.ncard := by
  classical
  let _ := Fintype.ofFinite A
  have hm : Set.MapsTo f (↑(Finset.univ : Finset A)) (↑hs.toFinset) :=
    fun x _ => hs.mem_toFinset.mpr (hf x)
  have he : {y ∈ s | P y} = (↑(hs.toFinset.filter P) : Set B) := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hm,
    he, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card s hs, Finset.card_filter]
  calc
    _ ≤ ∑ y ∈ hs.toFinset, (1 + if P y then 1 else 0 : ℕ) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have he' : {x | f x = y} = (↑(Finset.univ.filter fun x => f x = y) : Set A) := by
        ext x
        simp
      rw [← Set.ncard_coe_finset, ← he']
      have hys := hs.mem_toFinset.mp hy
      split
      · exact h₂ y hys
      · exact h₁ y hys ‹¬ P y›
    _ = _ := by simp [Finset.sum_add_distrib]

end RSFBase

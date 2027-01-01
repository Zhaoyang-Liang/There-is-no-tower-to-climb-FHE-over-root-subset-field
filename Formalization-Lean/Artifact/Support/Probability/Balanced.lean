import Artifact.Support.Probability.Exchangeable
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! # Uniform assignments of equally many positive and negative signs -/

namespace RSFBase
open scoped BigOperators

/-- Each assignment is represented once by its two disjoint supports. -/
abbrev Balanced (I : Type*) (r : ℕ) :=
  {s : Finset I × Finset I // s.1.card = r ∧ s.2.card = r ∧ Disjoint s.1 s.2}

variable {I : Type*} [DecidableEq I] {r : ℕ}

def Balanced.entry (s : Balanced I r) (i : I) : ℝ :=
  (if i ∈ s.val.1 then 1 else 0) - (if i ∈ s.val.2 then 1 else 0)

def Balanced.map (e : Equiv.Perm I) (s : Balanced I r) : Balanced I r :=
  ⟨(s.val.1.map e.toEmbedding, s.val.2.map e.toEmbedding), by
    simpa only [Finset.card_map, Finset.disjoint_map] using s.property⟩

theorem Balanced.invariant : SwapInvariant (Balanced.entry (I := I) (r := r)) := by
  intro i j
  let e := Equiv.swap i j
  have h : Function.Involutive (Balanced.map (r := r) e) := by
    intro s
    apply Subtype.ext
    apply Prod.ext <;> ext k <;> simp [Balanced.map, Finset.mem_map_equiv, e]
  refine ⟨h.toPerm, fun s k => ?_⟩
  change (Balanced.map e s).entry k = _
  simp [Balanced.entry, Balanced.map, Finset.mem_map_equiv, e]

variable [Fintype I]

theorem Balanced.nonempty (hr : 2 * r ≤ Fintype.card I) : Nonempty (Balanced I r) := by
  obtain ⟨s, hs, hs'⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ]; omega)
  obtain ⟨t, ht, ht'⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ \ s).card by
      rw [Finset.card_sdiff_of_subset hs, Finset.card_univ, hs']; omega)
  exact ⟨⟨(s,t), hs', ht', Finset.disjoint_left.mpr
    fun _ hi hj => (Finset.mem_sdiff.mp (ht hj)).2 hi⟩⟩

private theorem sum_support (s : Finset I) : (∑ i, if i ∈ s then (1:ℝ) else 0) = s.card := by
  rw [← Finset.sum_filter]
  simp

theorem Balanced.zero_sum (s : Balanced I r) : ∑ i, s.entry i = 0 := by
  simp only [entry, Finset.sum_sub_distrib, sum_support, s.property.1, s.property.2.1, sub_self]

theorem Balanced.energy (s : Balanced I r) : ∑ i, s.entry i ^ 2 = 2 * r := by
  have he (i : I) : s.entry i ^ 2 =
      (if i ∈ s.val.1 then (1:ℝ) else 0) + (if i ∈ s.val.2 then 1 else 0) := by
    by_cases h : i ∈ s.val.1
    · simp [entry, h, Finset.disjoint_left.mp s.property.2.2 h]
    · by_cases h' : i ∈ s.val.2 <;> simp [entry, h, h']
  simp only [he, Finset.sum_add_distrib, sum_support, s.property.1, s.property.2.1, two_mul]

end RSFBase

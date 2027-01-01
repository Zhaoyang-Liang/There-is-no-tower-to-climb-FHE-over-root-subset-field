import Artifact.Support.Combinatorics.ConjugationLayers
import Mathlib.Algebra.BigOperators.Intervals

/-! # Counts of conjugatable representatives, including singleton orbits -/

namespace RSFBase
open Set
variable {ι : Type*} [DecidableEq ι] [Finite ι] {k r s : ℕ}
    (c : Equiv.Perm ι) (hinv : Function.Involutive c) (hfree : ∀ i, c i ≠ i)
    {R : Set (powersetCard ι k)}

/-- A representative is eligible when it is within r steps of its conjugate. -/
def eligibleSlots (c : Equiv.Perm ι) (R : Set (powersetCard ι k)) (r : ℕ) :
    Set (powersetCard ι k) :=
  {T | T ∈ R ∧ replacementDistance T (subsetConjugation k c T) ≤ r}

/-- Fixed slots are counted once. Every positive-distance layer has paired
orientations, so only s−1 of the s orientation bits can be chosen independently. -/
def eligibleSlotCount (n k r : ℕ) : ℕ :=
  (if Even k then n.choose (k / 2) else 0) +
    ∑ s ∈ Finset.Icc 1 (min r k) with s % 2 = k % 2,
      2 ^ (s - 1) * n.choose s * (n - s).choose ((k - s) / 2)

variable (hcover : ∀ T, T ∈ R ∨ subsetConjugation k c T ∈ R)
    (huniq : ∀ T ∈ R, subsetConjugation k c T ∈ R → subsetConjugation k c T = T)

include hinv hcover huniq in
theorem two_mul_ncard_positive_layer (hs : 0 < s) :
    2 * (R ∩ conjugationLayer c k s).ncard = (conjugationLayer c k s).ncard := by
  let C := subsetConjugation k c
  let E := R ∩ conjugationLayer c k s
  have hc : Function.Involutive C := subsetConjugation_involutive k c hinv
  have hmem (T) : T ∈ conjugationLayer c k s ↔ C T ∈ conjugationLayer c k s := by
    change replacementDistance T (C T) = s ↔ replacementDistance (C T) (C (C T)) = s
    rw [hc, replacementDistance_symm]
  have hd : Disjoint E (C '' E) := by
    rw [Set.disjoint_left]
    rintro _ hT ⟨U, hU, rfl⟩
    have hu : C U = U := huniq U hU.1 hT.1
    have hu' : replacementDistance U (C U) = s := hU.2
    rw [hu, (replacementDistance_eq_zero U U).mpr rfl] at hu'
    omega
  have he : E ∪ C '' E = conjugationLayer c k s := by
    ext T
    constructor
    · rintro (h | ⟨U, h, rfl⟩)
      · exact h.2
      · exact (hmem U).mp h.2
    · intro ht
      rcases hcover T with h | h
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr ⟨C T, ⟨h, (hmem T).mp ht⟩, hc T⟩
  calc
    2 * E.ncard = (E ∪ C '' E).ncard := by
      rw [Set.ncard_union_eq hd, Set.ncard_image_of_injective _ C.injective, two_mul]
    _ = _ := by rw [he]

include hinv hfree hcover huniq in
theorem ncard_positive_layer (hs : 0 < s) (hsk : s ≤ k) :
    (R ∩ conjugationLayer c k s).ncard =
      if s % 2 = k % 2 then
        2 ^ (s - 1) * (Nat.card ι / 2).choose s * (Nat.card ι / 2 - s).choose ((k - s) / 2)
      else 0 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_ncard_positive_layer c hinv hcover huniq hs,
    ncard_conjugationLayer c hinv hfree hsk]
  split
  · rw [← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hs]
  · rw [mul_zero]

include hinv hfree hcover in
theorem ncard_eligible_zero :
    (eligibleSlots c R 0).ncard = if Even k then (Nat.card ι / 2).choose (k / 2) else 0 := by
  have he : eligibleSlots c R 0 = conjugationLayer c k 0 := by
    ext T
    change T ∈ R ∧ replacementDistance T (subsetConjugation k c T) ≤ 0 ↔
      replacementDistance T (subsetConjugation k c T) = 0
    rw [Nat.le_zero]
    exact ⟨And.right, fun h => ⟨(hcover T).elim id (fun h' =>
      (replacementDistance_eq_zero _ _).mp h ▸ h'), h⟩⟩
  rw [he, ncard_conjugationLayer c hinv hfree (Nat.zero_le k)]
  simp [Nat.even_iff, eq_comm]

theorem ncard_eligible_succ (R : Set (powersetCard ι k)) (r : ℕ) :
    (eligibleSlots c R (r + 1)).ncard =
      (eligibleSlots c R r).ncard + (R ∩ conjugationLayer c k (r + 1)).ncard := by
  have hd : Disjoint (eligibleSlots c R r) (R ∩ conjugationLayer c k (r + 1)) := by
    rw [Set.disjoint_left]
    intro T ht hT
    have h : replacementDistance T (subsetConjugation k c T) ≤ r := ht.2
    have h' : replacementDistance T (subsetConjugation k c T) = r + 1 := hT.2
    omega
  have he : eligibleSlots c R (r + 1) =
      eligibleSlots c R r ∪ (R ∩ conjugationLayer c k (r + 1)) := by
    ext T
    simp only [eligibleSlots, conjugationLayer, Set.mem_ofPred_eq, mem_union, Set.mem_inter_iff]
    rw [← and_or_left]
    exact and_congr_right fun _ => by omega
  rw [he, Set.ncard_union_eq hd]

include hinv hfree hcover huniq in
/-- Exact count at every radius. The sum truncates at k and at the radius,
and the binomial factors vanish for infeasible choices of pairs. -/
theorem ncard_eligibleSlots (r : ℕ) :
    (eligibleSlots c R r).ncard = eligibleSlotCount (Nat.card ι / 2) k r := by
  have hc (s : ℕ) (hs : s ≤ k) :
      (eligibleSlots c R s).ncard =
      (if Even k then (Nat.card ι / 2).choose (k / 2) else 0) +
      ∑ t ∈ Finset.Icc 1 s, if t % 2 = k % 2 then
        2 ^ (t - 1) * (Nat.card ι / 2).choose t * (Nat.card ι / 2 - t).choose ((k - t) / 2)
        else 0 := by
    induction s with
    | zero => simpa using ncard_eligible_zero c hinv hfree hcover
    | succ s ih =>
      rw [ncard_eligible_succ, ih (by omega),
        ncard_positive_layer c hinv hfree hcover huniq (by omega) hs,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1), add_assoc]
  have he : eligibleSlots c R r = eligibleSlots c R (min r k) := by
    ext T
    have h : replacementDistance T (subsetConjugation k c T) ≤ k :=
      (Finset.card_le_card Finset.sdiff_subset).trans_eq (powersetCard.card_eq T)
    simp only [eligibleSlots, Set.mem_ofPred_eq, le_min_iff, h, and_true]
  rw [he, hc _ (min_le_right _ _), eligibleSlotCount, Finset.sum_filter]

end RSFBase

import Artifact.Support.Combinatorics.Enumeration
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Radial exponents and summation over sorted subsets -/

namespace RSFBase

open Finset

variable {k : ℕ}

/-- The initial exponents plus one contribution from every remaining position
sum to the number of unordered pairs. Indices start at zero. -/
theorem sum_initial_radial_exponents_add_tail (hk : 2 ≤ k) :
    (∑ a ∈ range ((k - 1) / 2), (2 * (k - 2) - 4 * a)) +
      (k - 1 - (k - 1) / 2) = k.choose 2 := by
  let n := (k - 1) / 2
  let A := ∑ a ∈ range n, (2 * (k - 2) - 4 * a)
  have hs : A + 4 * (∑ a ∈ range n, a) = n * (2 * (k - 2)) := by
    unfold A
    rw [mul_sum, ← sum_add_distrib]
    refine (sum_const_nat (s := range n) (m := 2 * (k - 2)) ?_).trans (by rw [card_range])
    intro a ha
    have := mem_range.mp ha
    exact Nat.sub_add_cancel (by omega)
  have hpred (t : ℕ) : t * (t - 1) + t = t * t := by
    cases t <;> simp [Nat.mul_succ]
  have hkm : n * (k - 2) + n = n * (k - 1) := by
    rw [← Nat.mul_succ, show (k - 2).succ = k - 1 by omega]
  have hA : A + 2 * n * n = 2 * n * (k - 1) := by
    nlinarith only [hs, hpred n, sum_range_id_mul_two n, hkm]
  have hc : k.choose 2 * 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, ← sum_range_id, sum_range_id_mul_two]
  change A + (k - 1 - n) = k.choose 2
  rcases show k - 1 = 2 * n ∨ k - 1 = 2 * n + 1 by omega with h | h
  · rw [show k - 1 - n = n by omega]
    rw [h] at hA
    rw [show k * (k - 1) = (2 * n + 1) * (2 * n) by
      rw [h, show k = 2 * n + 1 by omega]] at hc
    nlinarith only [hA, hc]
  · rw [show k - 1 - n = n + 1 by omega]
    rw [h] at hA
    rw [show k * (k - 1) = (2 * n + 2) * (2 * n + 1) by
      rw [h, show k = 2 * n + 2 by omega]] at hc
    nlinarith only [hA, hc]

theorem sum_initial_radial_exponents (hk : 2 ≤ k) :
    (∑ a ∈ range ((k - 1) / 2), (2 * (k - 2) - 4 * a)) =
      k.choose 2 - (k - 1 - (k - 1) / 2) := by
  rw [← sum_initial_radial_exponents_add_tail hk, Nat.add_sub_cancel]

/-- The positive even powers contribute in the initial segment, and the
remaining sums over distances each contribute just one power. -/
theorem sum_radial_exponents (hk : 2 ≤ k) :
    (∑ a : Fin (k - 1), max 1 (2 * (k - 2) - 4 * a.val)) = k.choose 2 := by
  let n := (k - 1) / 2
  let f (a : ℕ) := max 1 (2 * (k - 2) - 4 * a)
  rw [Fin.sum_univ_eq_sum_range f, ← sum_initial_radial_exponents_add_tail hk]
  have hx : k - 1 = n + (k - 1 - n) := by omega
  conv_lhs => rw [hx, sum_range_add]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun a ha => ?_
    have := mem_range.mp ha
    exact max_eq_right (by omega)
  · rw [sum_const_nat (m := 1), card_range, Nat.mul_one]
    intro a _
    exact max_eq_left (by omega)

/-- A finite set admits a listing in nondecreasing order of any given scores.
The choice of order among ties does not matter. -/
theorem exists_sorted_fin_enumeration {ι β : Type*} [LinearOrder β] {n : ℕ}
    (s : Finset ι) (hs : s.card = n) (d : ι → β) :
    ∃ t : Fin n ↪ ι, univ.map t = s ∧ Monotone (d ∘ t) := by
  subst n
  obtain ⟨e, he⟩ := exists_fin_enumeration s
  refine ⟨(Tuple.sort (d ∘ e)).toEmbedding.trans e, ?_, Tuple.monotone_sort (d ∘ e)⟩
  rw [← Finset.map_map, map_univ_equiv, he]

/-- Drop both distinctness and ordering in a product bound for subsets
containing a given point. Each sorted listing still determines its subset. -/
theorem sum_le_prod_sum_of_sorted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (d : ι → ℝ) (W : Fin (k - 1) → ι → ℝ) (F : Set.powersetCard ι k → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hW : ∀ a j, 0 ≤ W a j)
    (hzero : ∀ T, i ∉ T.val → F T = 0)
    (hbound : ∀ T, i ∈ T.val → ∀ t : Fin (k - 1) ↪ ι,
      univ.map t = T.val.erase i → Monotone (d ∘ t) → F T ≤ C * ∏ a, W a (t a)) :
    ∑ T, F T ≤ C * ∏ a, ∑ j ∈ univ.erase i, W a j := by
  let S := univ.filter (fun T : Set.powersetCard ι k => i ∈ T.val)
  have hi (T : S) : i ∈ T.val.val := (mem_filter.mp T.property).2
  have enum (T : S) : ∃ t : Fin (k - 1) ↪ ι,
      univ.map t = T.val.val.erase i ∧ Monotone (d ∘ t) := by
    apply exists_sorted_fin_enumeration
    rw [card_erase_of_mem (hi T), Set.powersetCard.card_eq]
  choose t ht hmono using enum
  have hsum : ∑ T, F T = ∑ T : S, F T.val := by
    rw [sum_coe_sort]
    exact (sum_subset (subset_univ _) fun T hT hx =>
      hzero T (fun hi => hx (mem_filter.mpr ⟨hT, hi⟩))).symm
  rw [hsum, prod_univ_sum (κ := fun _ => ι) (fun _ => univ.erase i) W, mul_sum]
  refine sum_le_sum_of_injOn (fun T : S => (t T : Fin (k - 1) → ι)) ?_ ?_ ?_ ?_
  · intro T _ U _ he
    have et : t T = t U := DFunLike.coe_injective he
    have he' : T.val.val.erase i = U.val.val.erase i := by
      rw [← ht T, ← ht U, et]
    exact Subtype.ext (Subtype.ext ((insert_erase (hi T)).symm.trans
      ((congrArg (insert i) he').trans (insert_erase (hi U)))))
  · intro f hf
    obtain ⟨T, _, rfl⟩ := mem_image.mp hf
    refine Fintype.mem_piFinset.mpr fun a => mem_erase.mpr ⟨?_, mem_univ _⟩
    have hmem : t T a ∈ T.val.val.erase i := ht T ▸ mem_map_of_mem (t T) (mem_univ a)
    exact (mem_erase.mp hmem).1
  · exact fun T _ => hbound _ (hi T) (t T) (ht T) (hmono T)
  · exact fun f _ _ => mul_nonneg hC (prod_nonneg fun a _ => hW a (f a))

end RSFBase

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting points and exact-period tuples over finite fields

All estimates use natural numbers. Products by the small denominators keep
strict inequalities intact even when the relevant powers are not divisible.
-/

namespace RSFBase

variable {p s q k d e N t : ℕ}

/-- A disjoint reflected image gives 2d ≤ q^k. Allowing at most q^(k-1)
extra points still uses at most five sixths of the ambient tuples. -/
theorem point_count_le_five_sixths (hq : 3 ≤ q) (hk : 1 ≤ k)
    (hd : 2 * d ≤ q ^ k) (he : e ≤ q ^ (k - 1)) (hN : N ≤ d + e) :
    6 * N ≤ 5 * q ^ k := by
  have hu := (Nat.mul_le_mul_left 3 he).trans (Nat.mul_le_mul_right _ hq)
  rw [← pow_succ', Nat.sub_add_cancel hk] at hu
  omega

/-- A geometric sum bound. Including j = 0 only strengthens it. -/
theorem short_period_sum_range_lt (hpk : 9 ≤ p ^ k) (s : ℕ) :
    8 * (∑ j ∈ Finset.range s, (p ^ j) ^ k) < (p ^ s) ^ k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, pow_succ' p s, mul_pow]
    exact lt_of_lt_of_le (show 8 * (∑ j ∈ Finset.range s, (p ^ j) ^ k) +
      8 * (p ^ s) ^ k < 9 * (p ^ s) ^ k by omega) (Nat.mul_le_mul_right _ hpk)

/-- Tuples fixed by a smaller positive Frobenius power occupy strictly
less than one eighth of the full set of tuples. -/
theorem short_period_sum_lt (hp : 3 ≤ p) (hk : 2 ≤ k) (s : ℕ) :
    8 * (∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ k) < (p ^ s) ^ k := by
  have hpk : 9 ≤ p ^ k := (Nat.pow_le_pow_left hp 2).trans
    (Nat.pow_le_pow_right (by omega) hk)
  apply lt_of_le_of_lt _ (short_period_sum_range_lt hpk s)
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum_of_subset
    (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)

/-- More exact-period tuples than points are available after removal of
all shorter-period tuples. -/
theorem point_count_add_short_period_lt (hp : 3 ≤ p) (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hd : 2 * d ≤ (p ^ s) ^ k) (he : e ≤ (p ^ s) ^ (k - 1)) (hN : N ≤ d + e)
    (ht : t ≤ ∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ k) : N + t < (p ^ s) ^ k := by
  have hq : 3 ≤ p ^ s := hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) hs)
  have hn := point_count_le_five_sixths hq (by omega : 1 ≤ k) hd he hN
  have hh := (Nat.mul_le_mul_left 8 ht).trans_lt (short_period_sum_lt hp hk s)
  omega

end RSFBase

import Artifact.Support.Analysis.RadialWeight
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-! # Products of pairwise distances compared with radial weights -/

namespace RSFBase

variable {ι E : Type*} [NormedAddCommGroup E] {n k : ℕ}

private theorem sum_four_mul_val (n : ℕ) :
    ∑ a : Fin n, 4 * a.val = 2 * (n * (n - 1)) := by
  rw [← Finset.sum_range (fun a => 4 * a)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel]; ring

/-- Count each unordered pair once, using the larger index as the outer index. -/
theorem sq_prod_distances_eq [DecidableEq ι] (α : ι → E) (t : Fin n ↪ ι)
    (S : Finset ι) (ht : Finset.univ.map t = S) :
    (∏ j ∈ S, ∏ l ∈ S.erase j, ‖α j - α l‖) ^ 2 =
      ∏ b, ∏ a ∈ Finset.Iio b, ‖α (t b) - α (t a)‖ ^ 4 := by
  have he : (∏ j ∈ S, ∏ l ∈ S.erase j, ‖α j - α l‖) =
      ∏ a, ∏ b ∈ ({a} : Finset (Fin n))ᶜ, ‖α (t a) - α (t b)‖ := by
    rw [← ht, Finset.prod_map]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.map_erase, Finset.prod_map, Finset.compl_singleton]
  rw [he, ← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag
    (fun b a => ‖α (t a) - α (t b)‖), ← Finset.prod_pow]
  have hswap :
      (∏ b, ∏ a ∈ Finset.Iio b, ‖α (t b) - α (t a)‖ ^ 4) =
        ∏ a, ∏ b ∈ Finset.Ioi a, ‖α (t b) - α (t a)‖ ^ 4 := by
    simp_rw [show ∀ b : Fin n, Finset.Iio b = Finset.univ.filter (fun a => a < b)
      from fun b => by ext; simp, show ∀ a : Fin n, Finset.Ioi a =
      Finset.univ.filter (fun b => a < b) from fun a => by ext; simp, Finset.prod_filter]
    rw [Finset.prod_comm]
  rw [hswap]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [norm_sub_rev (α (t a)) (α (t b))]
  ring

/-- Collect the powers of the radial distances and of a common factor. -/
theorem prod_pair_radialWeight (r : Fin (k - 1) → ℝ) (δ : ℝ) :
    (∏ b, ∏ _a ∈ Finset.Iio b, (δ * r b) ^ 4) / (∏ a, r a) ^ (2 * (k - 2)) =
      δ ^ (2 * ((k - 1) * (k - 2))) * ∏ a, radialWeight k a.val (r a) := by
  have he : (∏ b, ∏ _a ∈ Finset.Iio b, (δ * r b) ^ 4) =
      δ ^ (2 * ((k - 1) * (k - 2))) * ∏ a, r a ^ (4 * a.val) := by
    simp_rw [Finset.prod_const, Fin.card_Iio, ← pow_mul, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_four_mul_val,
      show k - 1 - 1 = k - 2 by omega]
  rw [he]
  simp only [radialWeight, Finset.prod_div_distrib, Finset.prod_pow, mul_div_assoc]

/-- Ordered radii bound the distance to any earlier point by twice the later radius. -/
theorem pair_radialWeight_upper (x : Fin (k - 1) → E) (z : E)
    (hs : Monotone fun a => ‖x a - z‖) :
    (∏ b, ∏ a ∈ Finset.Iio b, ‖x b - x a‖ ^ 4) / (∏ a, ‖x a - z‖) ^ (2 * (k - 2)) ≤
      (2 : ℝ) ^ (2 * ((k - 1) * (k - 2))) * ∏ a, radialWeight k a.val ‖x a - z‖ := by
  rw [← prod_pair_radialWeight (fun a => ‖x a - z‖) 2]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) _)
  refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ =>
    pow_nonneg (norm_nonneg _) _) fun b _ => ?_
  refine Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _) fun a ha => ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [two_mul, ← dist_eq_norm, ← dist_eq_norm]
  refine (dist_triangle (x b) z (x a)).trans (add_le_add le_rfl ?_)
  rw [dist_comm, dist_eq_norm, dist_eq_norm]
  exact hs (Finset.mem_Iio.mp ha).le

/-- A separation estimate yields the reverse comparison without ordering the radii. -/
theorem pair_radialWeight_lower (x : Fin (k - 1) → E) (z : E) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ a b, a < b → δ * ‖x b - z‖ ≤ ‖x b - x a‖) :
    δ ^ (2 * ((k - 1) * (k - 2))) * (∏ a, radialWeight k a.val ‖x a - z‖) ≤
      (∏ b, ∏ a ∈ Finset.Iio b, ‖x b - x a‖ ^ 4) / (∏ a, ‖x a - z‖) ^ (2 * (k - 2)) := by
  rw [← prod_pair_radialWeight (fun a => ‖x a - z‖) δ]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) _)
  refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ =>
    pow_nonneg (mul_nonneg hδ.le (norm_nonneg _)) _) fun b _ => ?_
  refine Finset.prod_le_prod (fun _ _ => pow_nonneg (mul_nonneg hδ.le (norm_nonneg _)) _)
    fun a ha => ?_
  exact pow_le_pow_left₀ (mul_nonneg hδ.le (norm_nonneg _)) (hs a b (Finset.mem_Iio.mp ha)) 4

end RSFBase

import Artifact.Support.Analysis.RadialWeight
import Artifact.Support.Combinatorics.CyclicDistance
import Mathlib.Analysis.PSeries

/-! # Summing radial weights around a cyclically ordered row -/

namespace RSFBase
open Finset
variable {m k : ℕ}

/-- At any fixed cyclic distance there are at most two labels. -/
theorem card_filter_cyclicDistance_le_two (i : Fin m) (s : Finset (Fin m)) (n : ℕ) :
    (s.filter (fun j => cyclicDistance i j = n)).card ≤ 2 := by
  let δ (j : Fin m) := if i.val ≤ j.val then j.val - i.val else j.val + m - i.val
  have hinj : Function.Injective δ := by
    intro a b hab
    apply Fin.ext
    unfold δ at hab
    split_ifs at hab <;> omega
  rw [← card_image_of_injective _ hinj]
  apply (card_le_card (t := {n, m - n}) ?_).trans card_le_two
  intro r hr
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
  have he := (mem_filter.mp hj).2
  rw [mem_insert, mem_singleton]
  unfold cyclicDistance Nat.dist at he
  unfold δ
  split <;> omega

/-- The reciprocal-square sum is uniform in the length of the cycle. -/
theorem sum_inv_sq_cyclicDistance_le (i : Fin m) :
    ∑ j ∈ univ.erase i, ((cyclicDistance i j : ℝ) ^ 2)⁻¹ ≤ 4 := by
  have hm (j : Fin m) (hj : j ∈ univ.erase i) : cyclicDistance i j ∈ Ioo 0 m := by
    refine mem_Ioo.mpr ⟨cyclicDistance_pos (mem_erase.mp hj).1.symm, ?_⟩
    exact (cyclicDistance_le_half i j).trans_lt
      (Nat.div_lt_self (Nat.zero_lt_of_lt i.isLt) (by decide))
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ n ∈ Ioo 0 m, 2 * ((n : ℝ) ^ 2)⁻¹ := by
      refine sum_le_sum fun n _ => ?_
      have h := card_filter_cyclicDistance_le_two i (univ.erase i) n
      have hc : (((univ.erase i).filter (fun j => cyclicDistance i j = n)).card : ℝ) ≤ 2 := by
        exact_mod_cast h
      refine le_trans (sum_le_card_nsmul _ _ (((n : ℝ) ^ 2)⁻¹) ?_) ?_
      · intro j hj
        rw [(mem_filter.mp hj).2]
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ 4 := by
      rw [← Finset.mul_sum]
      have h := sum_Ioo_inv_sq_le (α := ℝ) 0 m
      norm_num at h
      linarith

/-- A distance lower bound by cyclic separation controls all inverse powers
of order at least two. -/
theorem sum_inv_pow_of_cyclicDistance_le {r : ℕ} (hr : 2 ≤ r)
    (i : Fin m) (d : Fin m → ℝ)
    (hl : ∀ j, j ≠ i → (cyclicDistance i j : ℝ) / m ≤ d j) :
    ∑ j ∈ univ.erase i, (d j ^ r)⁻¹ ≤ 4 * (m : ℝ) ^ r := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  calc
    _ ≤ ∑ j ∈ univ.erase i, (m : ℝ) ^ r * ((cyclicDistance i j : ℝ) ^ 2)⁻¹ := by
      refine sum_le_sum fun j hj => ?_
      have hji := (mem_erase.mp hj).1
      have hn := cyclicDistance_pos hji.symm
      have hn' : 0 < (cyclicDistance i j : ℝ) / m := div_pos (Nat.cast_pos.mpr hn) hm
      apply (inv_anti₀ (pow_pos hn' r) (pow_le_pow_left₀ hn'.le (hl j hji) r)).trans
      rw [div_pow, inv_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_pow_le_inv_pow_of_le (Nat.one_le_cast.mpr hn) hr) (pow_nonneg hm.le _)
    _ ≤ 4 * (m : ℝ) ^ r := by
      rw [← mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (sum_inv_sq_cyclicDistance_le i) (pow_nonneg hm.le _)

/-- A row with bounded distances and cyclic separation has the prescribed
uniform power-sum bound. A negative exponent has magnitude at least two,
so the inverse-power estimate introduces no logarithmic loss. -/
theorem sum_radialWeight_le (a : Fin (k - 1)) (i : Fin m) (d : Fin m → ℝ)
    (hl : ∀ j, j ≠ i → (cyclicDistance i j : ℝ) / m ≤ d j)
    (hu : ∀ j, j ≠ i → d j ≤ 16) :
    ∑ j ∈ univ.erase i, radialWeight k a.val (d j) ≤
      4 * 16 ^ (4 * k) * (m : ℝ) ^ max 1 (2 * (k - 2) - 4 * a.val) := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hd (j : Fin m) (hj : j ≠ i) : 0 < d j :=
    (div_pos (Nat.cast_pos.mpr (cyclicDistance_pos hj.symm)) hm).trans_le (hl j hj)
  by_cases h : 2 * (k - 2) ≤ 4 * a.val
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left (by decide : 0 ≤ 1), pow_one]
    have hb (j : Fin m) (hj : j ∈ univ.erase i) : radialWeight k a.val (d j) ≤ 16 ^ (4 * k) := by
      have hji := (mem_erase.mp hj).1
      rw [radialWeight, div_eq_mul_inv, ← pow_sub₀ _ (hd j hji).ne' h]
      exact (pow_le_pow_left₀ (hd j hji).le (hu j hji) _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hc : ((univ.erase i).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (card_le_univ (univ.erase i)).trans_eq (Fintype.card_fin m)
    apply (sum_le_card_nsmul _ _ _ hb).trans
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num)) hc
      (by positivity) (by positivity)
  · have hr : 2 ≤ 2 * (k - 2) - 4 * a.val := by omega
    rw [max_eq_right (by omega : 1 ≤ 2 * (k - 2) - 4 * a.val)]
    calc
      _ = ∑ j ∈ univ.erase i, (d j ^ (2 * (k - 2) - 4 * a.val))⁻¹ := by
        refine sum_congr rfl fun j hj => ?_
        rw [radialWeight, pow_sub₀ _ (hd j (mem_erase.mp hj).1).ne' (le_of_not_ge h),
          ← div_eq_mul_inv, inv_div]
      _ ≤ _ := (sum_inv_pow_of_cyclicDistance_le hr i d hl).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))) (by positivity))

end RSFBase

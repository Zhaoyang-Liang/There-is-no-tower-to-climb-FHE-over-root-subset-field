import Artifact.Support.Combinatorics.CyclicDistance
import Artifact.Article.Bases.RowNorms

/-! # Uniform root spacing in terms of cyclic index distance -/

namespace RSF
open RSFBase Complex
open scoped Real

variable {m : ℕ}

/-- The norm of the chord is unchanged on replacing an arc by its complement. -/
private theorem indexedCenter_chord (i j : Fin m) :
    ‖indexedCenter j - indexedCenter i‖ =
      ‖2 * Real.sin (π * ((cyclicDistance i j : ℝ) / m))‖ := by
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [norm_sub_rev, cyclicDistance_comm]
    exact this j i (le_of_not_ge hij)
  have h := norm_exp_I_mul_ofReal_sub_one (sectorAngle j - sectorAngle i)
  rw [ofReal_sub, mul_comm, sub_mul, exp_sub, div_sub_one (exp_ne_zero _),
    norm_div, norm_exp_ofReal_mul_I, div_one] at h
  have ha : (sectorAngle j - sectorAngle i) / 2 =
      π * (((j.val - i.val : ℕ) : ℝ) / m) := by
    rw [Nat.cast_sub hij]
    unfold sectorAngle
    ring
  rw [indexedCenter_phase, indexedCenter_phase, h, ha, cyclicDistance_of_le hij]
  rcases le_total (j.val - i.val) (m - (j.val - i.val)) with hd | hd
  · rw [min_eq_left hd]
  · rw [min_eq_right hd, Nat.cast_sub (by omega : j.val - i.val ≤ m)]
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have he (x : ℝ) : π * (((m : ℝ) - x) / m) = π - π * (x / m) := by
      field_simp
    rw [he, Real.sin_pi_sub]

/-- Jordan's inequality controls the chord on the shorter half of the circle. -/
theorem indexedCenter_distance_bounds (i j : Fin m) :
    4 * ((cyclicDistance i j : ℝ) / m) ≤ ‖indexedCenter j - indexedCenter i‖ ∧
    ‖indexedCenter j - indexedCenter i‖ ≤ 8 * ((cyclicDistance i j : ℝ) / m) := by
  let t := (cyclicDistance i j : ℝ) / m
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 2 * t ≤ 1 := by
    rw [show t = (cyclicDistance i j : ℝ) / m from rfl, ← mul_div_assoc, div_le_iff₀ hm, one_mul]
    exact_mod_cast (show 2 * cyclicDistance i j ≤ m by
      have := cyclicDistance_le_half i j
      omega)
  have hlow : 2 * t ≤ Real.sin (π * t) := by
    simpa only [show π / 2 * (2 * t) = π * t by ring] using
      Real.le_sin_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht) ht'
  have hupp : Real.sin (π * t) ≤ 4 * t :=
    (Real.sin_le (mul_nonneg Real.pi_pos.le ht)).trans
      (mul_le_mul_of_nonneg_right Real.pi_le_four ht)
  have h0 : 0 ≤ 2 * Real.sin (π * t) := by linarith
  rw [indexedCenter_chord, Real.norm_of_nonneg h0]
  change 4 * t ≤ 2 * Real.sin (π * t) ∧ 2 * Real.sin (π * t) ≤ 8 * t
  constructor <;> linarith

/-- Each root differs from the unit center of its sector by at most 4/m. -/
theorem root_center_distance (hm : 2 ≤ m) (hev : Even m) {z : ℂ}
    (hz : z ^ m - z + 2 = 0) {i : Fin m} (hi : sectorCenter m z = indexedCenter i) :
    ‖z - indexedCenter i‖ ≤ 4 / (m : ℝ) := by
  obtain ⟨a, ha, he⟩ := root_polar hm hev hz hi
  have h := polar_distance (r := ‖z‖) (s := 1) (by norm_num) (sectorAngle i + a) (sectorAngle i)
  rw [← he, ofReal_one, one_mul, one_mul, add_sub_cancel_left,
    abs_of_nonneg (sub_nonneg.mpr (norm_root_gt_one hz).le)] at h
  have h' : π / (2 * m) ≤ 2 / (m : ℝ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_le_four]) (by positivity)
  rw [indexedCenter_phase]
  exact h.trans ((add_le_add (root_radius_spread hm hev hz) (ha.le.trans h')).trans_eq
    (by ring))

/-- Uniform two-sided comparison with cyclic distance divided by m.
The small distances use the independent root-separation estimate. -/
theorem root_cyclic_distance (hm : 2 ≤ m) (hev : Even m) (v : Fin m → ℂ)
    (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i) (i j : Fin m) :
    (cyclicDistance i j : ℝ) / m ≤ ‖v j - v i‖ ∧
      ‖v j - v i‖ ≤ 16 * ((cyclicDistance i j : ℝ) / m) := by
  by_cases hij : i = j
  · subst j
    simp
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi := root_center_distance hm hev (hr i) (hv i)
  have hj := root_center_distance hm hev (hr j) (hv j)
  obtain ⟨hlo, hhi⟩ := indexedCenter_distance_bounds i j
  constructor
  · by_cases hd : cyclicDistance i j ≤ 2
    · exact (div_le_div_of_nonneg_right (by exact_mod_cast hd) hmp.le).trans
        (root_separation hm (hr j) (hr i) ((sector_labeling_injective hv).ne (Ne.symm hij)))
    · have h3 : 3 / (m : ℝ) ≤ (cyclicDistance i j : ℝ) / m :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show 3 ≤ cyclicDistance i j by omega)) hmp.le
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (indexedCenter j) (v j) (indexedCenter i)
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (v j) (v i) (indexedCenter i)
      rw [norm_sub_rev (indexedCenter j) (v j)] at h₁
      simp only [div_eq_mul_inv] at hi hj hlo h3 ⊢
      linarith only [hi, hj, hlo, h3, h₁, h₂, inv_pos.mpr hmp]
  · have h1 : 1 / (m : ℝ) ≤ (cyclicDistance i j : ℝ) / m :=
      div_le_div_of_nonneg_right (by exact_mod_cast cyclicDistance_pos hij) hmp.le
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (v j) (indexedCenter j) (v i)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (indexedCenter j) (indexedCenter i) (v i)
    rw [norm_sub_rev (indexedCenter i) (v i)] at h₂
    simp only [div_eq_mul_inv] at hi hj hhi h1 ⊢
    linarith only [hi, hj, hhi, h1, h₁, h₂]

end RSF

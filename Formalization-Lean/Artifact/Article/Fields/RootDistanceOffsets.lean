import Artifact.Article.Fields.CyclicRootDistance

/-! # Spacing of the offset tuples in the lower bound -/

namespace RSF
open RSFBase

variable {m k L : ℕ} [NeZero m]

/-- For an increasing tuple on the first half of the cycle, the initial
offsets are close to the root with label 0, the later offsets stay a positive distance
away, and every pair is separated on the scale of the later offset. -/
theorem root_distance_offsets (hm : 2 ≤ m) (hev : Even m) (v : Fin m → ℂ)
    (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i)
    (hk : 2 ≤ k) (hmL : m ≤ 8 * k * L)
    (t : Fin (k - 1) ↪ Fin m) (ht : StrictMono t)
    (hbound : ∀ a, 1 ≤ (t a).val ∧ (t a).val ≤ m / 2)
    (hgap : ∀ a b, a < b → (t b).val ≤ 2 * k * ((t b).val - (t a).val))
    (hnear : ∀ a, a.val < (k - 1) / 2 → (t a).val ≤ k)
    (hfar : ∀ a, (k - 1) / 2 ≤ a.val → L ≤ (t a).val) :
    let d := fun a => ‖v (t a) - v 0‖
    (∀ a, 0 < d a) ∧
    (∀ a, a.val < (k - 1) / 2 → d a ≤ 16 * (k : ℝ) / m) ∧
    (∀ a, (k - 1) / 2 ≤ a.val → 1 / (8 * (k : ℝ)) ≤ d a) ∧
    ∀ a b, a < b → (1 / (32 * (k : ℝ))) * d b ≤ ‖v (t b) - v (t a)‖ := by
  intro d
  have hmp : 0 < (m : ℝ) := by positivity
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hd (a) : ((t a).val : ℝ) / m ≤ d a ∧ d a ≤ 16 * (((t a).val : ℝ) / m) := by
    have he : cyclicDistance (0 : Fin m) (t a) = (t a).val := by
      rw [cyclicDistance_of_le (Nat.zero_le _), Fin.val_zero, Nat.sub_zero]
      exact min_eq_left (by have := (hbound a).2; omega)
    have h := root_cyclic_distance hm hev v hr hv 0 (t a)
    rwa [he] at h
  refine ⟨fun a => ?_, fun a ha => ?_, fun a ha => ?_, fun a b hab => ?_⟩
  · have hapos : 0 < ((t a).val : ℝ) := by exact_mod_cast (hbound a).1
    exact (div_pos hapos hmp).trans_le (hd a).1
  · refine (hd a).2.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hnear a ha) (by norm_num)) hmp.le
  · refine le_trans ?_ (hd a).1
    rw [div_le_div_iff₀ (by positivity) hmp, one_mul, mul_comm]
    exact_mod_cast (hmL.trans (Nat.mul_le_mul_left _ (hfar a ha)))
  · have hab' : (t a).val ≤ (t b).val := (ht hab).le
    have he : cyclicDistance (t a) (t b) = (t b).val - (t a).val := by
      rw [cyclicDistance_of_le hab']
      exact min_eq_left (by have := (hbound b).2; omega)
    have hdist := (root_cyclic_distance hm hev v hr hv (t a) (t b)).1
    rw [he] at hdist
    refine le_trans (mul_le_mul_of_nonneg_left (hd b).2 (by positivity)) (le_trans ?_ hdist)
    have h : ((t b).val : ℝ) ≤ 2 * k * (((t b).val - (t a).val : ℕ) : ℝ) := by
      exact_mod_cast hgap a b hab
    field_simp
    linarith only [h]

end RSF

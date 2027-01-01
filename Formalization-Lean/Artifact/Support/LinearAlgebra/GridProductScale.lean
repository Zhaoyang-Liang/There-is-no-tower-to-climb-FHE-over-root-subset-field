import Artifact.Support.LinearAlgebra.GridProductCost
import Mathlib.Analysis.SpecialFunctions.Choose

/-! # Rank, padding and product budgets for a growing family of grids -/

noncomputable section
namespace RSFBase.GridProductCost
open Asymptotics Filter

variable {k m n : ℕ}
variable {α : Type*} {l : Filter α}

/-- The real k-th root of the subset count. -/
def rankRoot (k m : ℕ) : ℝ := (m.choose k : ℝ) ^ (k : ℝ)⁻¹

theorem rankRoot_nonneg (k m : ℕ) : 0 ≤ rankRoot k m :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem rankRoot_le (hk : 0 < k) : rankRoot k m ≤ (m : ℝ) := by
  unfold rankRoot
  calc
    _ ≤ ((m : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.choose_le_pow m k) (by positivity)
    _ = _ := Real.pow_rpow_inv_natCast (by positivity) hk.ne'

theorem le_mul_rankRoot (hk : 0 < k) (h : k ≤ m) : (m : ℝ) ≤ k * rankRoot k m := by
  have hp : (m : ℝ) ^ k ≤ (k : ℝ) ^ k * (m.choose k : ℝ) := by
    exact_mod_cast pow_le_pow_mul_choose h
  have hr := Real.rpow_le_rpow (by positivity) hp (by positivity : 0 ≤ (k : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) hk.ne',
    Real.mul_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) hk.ne'] at hr
  exact hr

theorem replacement_count_bounds (hk : 2 ≤ k) (h : 2 * k ≤ m) :
    rankRoot k m ≤ ((k * (m - k) : ℕ) : ℝ) ∧
      ((k * (m - k) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * rankRoot k m := by
  constructor
  · apply (rankRoot_le (by omega : 0 < k)).trans
    have hmin : m ≤ k * (m - k) := le_trans (by omega : m ≤ 2 * (m - k))
      (Nat.mul_le_mul_right _ hk)
    exact_mod_cast hmin
  · rw [Nat.cast_mul, sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (by exact_mod_cast Nat.sub_le m k : ((m - k : ℕ) : ℝ) ≤ m)
      (le_mul_rankRoot (by omega) (by omega))

theorem replacement_count_isTheta (hk : 2 ≤ k) {m : α → ℕ} (hm : Tendsto m l atTop) :
    (fun t => ((k * (m t - k) : ℕ) : ℝ)) =Θ[l] (fun t => rankRoot k (m t)) := by
  have h := hm.eventually (eventually_ge_atTop (2 * k))
  constructor
  · refine IsBigO.of_bound ((k : ℝ) ^ 2) (h.mono ?_)
    intro t ht
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (rankRoot_nonneg _ _)]
    exact (replacement_count_bounds hk ht).2
  · refine IsBigO.of_bound 1 (h.mono ?_)
    intro t ht
    rw [Real.norm_of_nonneg (rankRoot_nonneg _ _), Real.norm_of_nonneg (Nat.cast_nonneg _),
      one_mul]
    exact (replacement_count_bounds hk ht).1

/-- With padding asymptotic to 2m, the compressed product count and the
number of positions in one transform have distinct leading constants. -/
theorem padded_counts (k : ℕ) {m n : α → ℕ} (hm : Tendsto m l atTop)
    (hn : (fun t => (n t : ℝ)) ~[l] (fun t => 2 * (m t : ℝ))) :
    ((fun t => ((n t).choose k : ℝ)) ~[l]
      (fun t => (2 : ℝ) ^ k * (m t).choose k)) ∧
    ((fun t => (n t : ℝ) ^ k) ~[l]
      (fun t => (2 : ℝ) ^ k * k.factorial * (m t).choose k)) := by
  have hnr : Tendsto n l atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ), hn.tendsto_atTop_iff]
    exact tendsto_atTop_mono' l (f₁ := fun t => (m t : ℝ))
      (Eventually.of_forall fun t => by dsimp; linarith [Nat.cast_nonneg (α := ℝ) (m t)])
      (tendsto_natCast_atTop_iff.mpr hm)
  have hmk : (fun t => ((m t).choose k : ℝ)) ~[l]
      (fun t => (m t : ℝ) ^ k / k.factorial) := (isEquivalent_choose k).comp_tendsto hm
  have hnk : (fun t => ((n t).choose k : ℝ)) ~[l]
      (fun t => (n t : ℝ) ^ k / k.factorial) := (isEquivalent_choose k).comp_tendsto hnr
  have hp : (fun t => (n t : ℝ) ^ k) ~[l] (fun t => (2 : ℝ) ^ k * (m t : ℝ) ^ k) := by
    simpa only [Pi.pow_def, mul_pow] using hn.pow k
  have hc : (fun _ : α => (2 : ℝ) ^ k) ~[l] (fun _ => (2 : ℝ) ^ k) := IsEquivalent.refl
  have hf : (fun _ : α => (k.factorial : ℝ)) ~[l] (fun _ => (k.factorial : ℝ)) :=
    IsEquivalent.refl
  constructor
  · refine hnk.trans ((hp.div hf).trans ?_)
    simpa only [Pi.mul_def, Pi.div_def, mul_div_assoc] using hc.mul hmk.symm
  · refine hp.trans ?_
    have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simpa only [Pi.mul_def, mul_assoc, mul_div_cancel₀ _ hfac] using
      (hc.mul hf).mul hmk.symm

private theorem nat_budget_of_bigO {f g : α → ℕ} {v : α → ℝ}
    (hv : ∀ᶠ t in l, 0 ≤ v t ∧ v t ≤ (g t : ℝ))
    (hf : (fun t => (f t : ℝ)) =O[l] v) :
    ∃ B : ℕ, ∀ᶠ t in l, f t ≤ B * g t := by
  obtain ⟨b, hb⟩ := isBigO_iff.mp hf
  refine ⟨⌈b⌉₊, ?_⟩
  filter_upwards [hv, hb] with t ht h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg ht.1] at h
  have he : (f t : ℝ) ≤ (⌈b⌉₊ : ℝ) * (g t : ℝ) :=
    h.trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil b) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _)))
  exact_mod_cast he

/-- Transfer asymptotic bounds on just the padding and the one-dimensional
transforms to the whole product. The filter can restrict the parameters to
those with available transform lengths and primitive roots. -/
theorem product_isBigO_of_line_bounds (hk : 2 ≤ k) {m n F G W : α → ℕ}
    (hsize : ∀ᶠ t in l, k < m t ∧ 2 * m t - k ≤ n t)
    (hn : (fun t => (n t : ℝ)) =O[l] (fun t => (m t : ℝ)))
    (hF : (fun t => (F t : ℝ)) =O[l] (fun t => (n t : ℝ) * Real.logb 2 (n t)))
    (hG : (fun t => (G t : ℝ)) =O[l] (fun t => (n t : ℝ) * Real.logb 2 (n t)))
    (hW : (fun t => (W t : ℝ)) =O[l] (fun t => (n t : ℝ))) :
    ((fun t => (work k (m t) (n t) (F t) (G t) : ℝ)) =O[l]
      (fun t => ((m t).choose k : ℝ) * Real.logb 2 ((m t).choose k))) ∧
    ((fun t => (space k (m t) (n t) (W t) : ℝ)) =O[l]
      (fun t => ((m t).choose k : ℝ))) := by
  have hlog : ∀ᶠ t in l, 0 ≤ (n t : ℝ) * Real.logb 2 (n t) ∧
      (n t : ℝ) * Real.logb 2 (n t) ≤ ((n t * Nat.clog 2 (n t) : ℕ) : ℝ) := by
    apply hsize.mono
    rintro t ⟨hm, hn'⟩
    have hn1 : 1 ≤ (n t : ℝ) := by exact_mod_cast (by omega : 1 ≤ n t)
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hn1), ?_⟩
    rw [Nat.cast_mul, ← Real.natCeil_logb_natCast, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  obtain ⟨C, hC⟩ := nat_budget_of_bigO (g := m)
    (Eventually.of_forall fun _ => ⟨Nat.cast_nonneg _, le_rfl⟩) hn
  obtain ⟨S, hS⟩ := nat_budget_of_bigO (g := n)
    (Eventually.of_forall fun _ => ⟨Nat.cast_nonneg _, le_rfl⟩) hW
  obtain ⟨L₁, h₁⟩ := nat_budget_of_bigO (g := fun t => n t * Nat.clog 2 (n t)) hlog hF
  obtain ⟨L₂, h₂⟩ := nat_budget_of_bigO (g := fun t => n t * Nat.clog 2 (n t)) hlog hG
  constructor
  · apply work_isBigO (C := C) (L := max L₁ L₂) hk
    filter_upwards [hsize, hC, h₁, h₂] with t ht hc hf hg
    exact ⟨ht.1, ht.2, hc, hf.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
      hg.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  · apply space_isBigO (C := C) (S := S) hk
    filter_upwards [hsize, hC, hS] with t ht hc hs
    exact ⟨ht.1, ht.2, hc, hs⟩

end RSFBase.GridProductCost

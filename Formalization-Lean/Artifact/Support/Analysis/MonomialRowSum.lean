import Artifact.Support.Analysis.MonomialRow

/-! # Absolute row sums for monomial symmetric evaluation -/

namespace RSFBase

open Fischer

variable {k m : ℕ}

/-- Pair complementary powers. The product of their excesses over one is nonnegative. -/
theorem sum_pow_fin_le_twice {r : ℝ} {n : ℕ} (hr : 1 ≤ r) (hp : r ^ n ≤ 3) :
    ∑ j : Fin (n + 1), r ^ j.val ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
  have hpair (j : Fin (n + 1)) : r ^ j.val + r ^ (Fin.revPerm j).val ≤ 4 := by
    have he : j.val + (Fin.revPerm j).val = n := by
      change j.val + j.rev.val = n
      rw [Fin.val_rev]
      omega
    have hn := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hr (n := j.val)))
      (sub_nonneg.mpr (one_le_pow₀ hr (n := (Fin.revPerm j).val)))
    rw [sub_mul, mul_sub, ← pow_add, he] at hn
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpair j)
  rw [Finset.sum_add_distrib, Equiv.sum_comp Fin.revPerm (fun j => r ^ j.val),
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
  linarith

/-- Each ordered exponent vector contributes to exactly one sorted tuple. -/
theorem sum_norm_monomialSymmValue_le [Fintype (RectTuple k m)] (x : Fin k → ℂ) :
    (∑ a : RectTuple k m, ‖monomialSymmValue (fun i => (a i).val) x‖) ≤
      ∏ i, ∑ j : Fin (m-k+1), ‖x i‖ ^ j.val := by
  classical
  let s := Finset.univ.image (fun a : RectTuple k m => occupancy a)
  have hs (b : Fin k → Fin (m-k+1)) (_ : b ∈ Finset.univ) : occupancy b ∈ s := by
    let a : RectTuple k m := ⟨b ∘ Tuple.sort b, Tuple.monotone_sort b⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
      (occupancy_eq_iff _ _).mpr ⟨Tuple.sort b, rfl⟩⟩
  rw [Fintype.prod_sum, ← Finset.sum_fiberwise_of_maps_to hs, Finset.sum_image
    occupancy_rectTuple_injective.injOn]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← coeff_generatingPolynomial, generatingPolynomial, coeff_prod_linearForm]
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun b _ => by simp only [norm_prod, norm_pow, le_refl]

/-- A uniform endpoint bound on the powers controls the full row sum. -/
theorem sum_norm_monomialSymmValue_le_of_pow [Fintype (RectTuple k m)]
    (h : k ≤ m) (x : Fin k → ℂ) (h₁ : ∀ i, 1 ≤ ‖x i‖)
    (h₃ : ∀ i, ‖x i‖ ^ (m-k) ≤ 3) :
    (∑ a : RectTuple k m, ‖monomialSymmValue (fun i => (a i).val) x‖) ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (m.choose k : ℝ) := by
  have hl : ((m-k+1 : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * (m.choose k : ℝ) := by
    have hb := Nat.pow_sub_le_descFactorial m k
    rw [Nat.descFactorial_eq_factorial_mul_choose, show m+1-k = m-k+1 by omega] at hb
    exact_mod_cast hb
  refine (sum_norm_monomialSymmValue_le x).trans ?_
  refine (Finset.prod_le_prod (s := Finset.univ) (fun i _ => Finset.sum_nonneg
    (fun j _ => pow_nonneg (norm_nonneg (x i)) j.val))
    (fun i _ => sum_pow_fin_le_twice (h₁ i) (h₃ i))).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end RSFBase

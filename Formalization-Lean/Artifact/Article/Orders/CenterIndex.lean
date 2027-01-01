import Artifact.Article.Fields.RootAngles

/-! # Uniqueness and conjugation of the sector indices -/

namespace RSF
open Complex
open scoped Real ComplexConjugate

/-- Each of the m sector centers has a unique index. -/
theorem indexedCenter_injective {m : ℕ} : Function.Injective (@indexedCenter m) := by
  intro i j h
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt i.isLt))
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp h
  apply_fun ((m : ℂ) * ·) at hk
  rw [mul_div_cancel₀ _ hm, mul_add, mul_div_cancel₀ _ hm] at hk
  have hxy : (i.val : ℂ) = (j.val : ℂ) + m * (k : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    linear_combination hk
  have hxy' : (i.val : ℤ) = (j.val : ℤ) + m * k := by exact_mod_cast hxy
  have he := congrArg (· % (m : ℤ)) hxy'
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at he
  exact Fin.ext (by exact_mod_cast he)

/-- Reversing Fin m is the zero-based form of the paper's conjugate index m+1-i. -/
theorem indexedCenter_rev {m : ℕ} (i : Fin m) :
    indexedCenter i.rev = conj (indexedCenter i) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt i.isLt))
  rw [indexedCenter, indexedCenter, ← exp_conj, map_div₀, map_mul, map_mul, map_add,
    map_mul, map_ofNat, map_natCast, map_one, conj_ofReal, conj_I, map_natCast,
    Fin.val_rev, Nat.cast_sub (by omega : i.val + 1 ≤ m)]
  refine exp_eq_exp_iff_exists_int.mpr ⟨1, ?_⟩
  push_cast
  apply mul_left_cancel₀ hm
  rw [mul_div_cancel₀ _ hm, mul_add, mul_div_cancel₀ _ hm]
  ring

end RSF

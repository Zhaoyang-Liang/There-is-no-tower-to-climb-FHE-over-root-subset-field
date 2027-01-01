import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort

/-! # Strict rearrangement for the sum of shifted squares -/

namespace RSFBase

variable {k : ℕ} {a b w : Fin k → ℕ}

/-- For increasing weights and a weakly increasing tuple, a permutation
strictly decreases the sum of shifted squares whenever the tuple changes. -/
theorem sum_sq_add_lt_of_permutation (ha : Monotone a) (hw : StrictMono w)
    (hp : ∃ σ : Equiv.Perm (Fin k), b = a ∘ σ) (hne : b ≠ a) :
    (∑ i, (b i + w i) ^ 2) < ∑ i, (a i + w i) ^ 2 := by
  obtain ⟨σ, rfl⟩ := hp
  have hcross : (∑ i, a (σ i) * w i) < ∑ i, a i * w i := by
    apply (ha.monovary hw.monotone).sum_comp_perm_mul_lt_sum_mul_iff.mpr
    intro hs
    apply hne
    apply Tuple.unique_monotone (τ := Equiv.refl _) _ ha
    intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact hs (hw h)
  have hsq : (∑ i, a (σ i) ^ 2) = ∑ i, a i ^ 2 :=
    Equiv.sum_comp σ fun i => a i ^ 2
  simp only [Function.comp_apply, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
  omega

/-- The position shifts for strictly increasing column exponents. -/
theorem sum_sq_shift_lt_of_permutation (ha : Monotone a)
    (hp : ∃ σ : Equiv.Perm (Fin k), b = a ∘ σ) (hne : b ≠ a) :
    (∑ i, (b i + i.val) ^ 2) < ∑ i, (a i + i.val) ^ 2 :=
  sum_sq_add_lt_of_permutation ha (fun _ _ hij => hij) hp hne

end RSFBase

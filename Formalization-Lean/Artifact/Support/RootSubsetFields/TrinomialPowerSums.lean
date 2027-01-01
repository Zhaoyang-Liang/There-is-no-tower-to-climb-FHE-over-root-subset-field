import Artifact.Support.RootSubsetFields.TupleDerivative
import Mathlib.LinearAlgebra.Lagrange

/-! # Power sums up to twice the degree minus three

Lagrange interpolation projects a polynomial of degree below m to its
leading slot. Applying this to the derivative times a power computes all
initial power sums of X^m - X + c without dividing by the exponent.
-/

namespace RootSubsetFields
open Polynomial

variable {ι F : Type*} [Fintype ι] [Field F] {m d : ℕ} {c : F} {α : ι → F}

/-- Coefficient projection in terms of the derivative, independent of the
chosen labels. -/
theorem sum_pow_div_derivative (hinj : Function.Injective α)
    (hc : Fintype.card ι = m) (hd : d < m) :
    (∑ i, α i ^ d / (subsetPoly α Finset.univ).derivative.eval (α i)) =
      if m - 1 = d then 1 else 0 := by
  classical
  have h : (X ^ d : F[X]).degree < (Finset.univ : Finset ι).card := by
    rw [degree_X_pow, Finset.card_univ, hc]
    exact_mod_cast hd
  simp_rw [eval_derivative_subsetPoly α _ (Finset.mem_univ _)]
  simpa only [Finset.card_univ, hc, coeff_X_pow, eval_pow, eval_X]
    using (Lagrange.coeff_eq_sum hinj.injOn h).symm

variable (hinj : Function.Injective α) (hc : Fintype.card ι = m)
  (hf : subsetPoly α Finset.univ = X ^ m - X + C c)

include hinj hf in
private theorem trinomial_pow_root (i : ι) : α i ^ m = α i - c := by
  have he := (eval_subsetPoly_eq_zero_iff hinj Finset.univ i).mpr (Finset.mem_univ _)
  rw [hf, eval_add, eval_sub, eval_pow, eval_X, eval_C] at he
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, add_sub_right_comm, he]

include hinj hc hf in
/-- For positive exponents less than m, only the (m-1)st sum can survive. -/
theorem sum_pow_trinomial_lt (hd : 0 < d) (hdm : d < m) :
    (∑ i, α i ^ d) = if m - 1 = d then (m : F) - 1 else 0 := by
  classical
  let D (i : ι) := (subsetPoly α Finset.univ).derivative.eval (α i)
  have he (i : ι) : α i ^ d =
      ((m : F) - 1) * (α i ^ d / D i) - ((m : F) * c) * (α i ^ (d - 1) / D i) := by
    have hn : D i ≠ 0 :=
      eval_derivative_subsetPoly_ne_zero hinj Finset.univ (Finset.mem_univ _)
    have hD : D i = (m : F) * α i ^ (m - 1) - 1 := by
      dsimp only [D]
      rw [hf, derivative_add, derivative_sub, derivative_X_pow, derivative_X, derivative_C]
      simp
    have hmul : α i * D i = ((m : F) - 1) * α i - (m : F) * c := by
      rw [hD, mul_sub, ← mul_assoc, mul_comm (α i) (m : F), mul_assoc,
        ← pow_succ', Nat.sub_add_cancel (show 1 ≤ m by omega), trinomial_pow_root hinj hf i]
      ring
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, eq_div_iff hn,
      show α i ^ d = α i ^ (d - 1) * α i from
        by rw [← pow_succ, Nat.sub_add_cancel hd],
      mul_assoc, hmul]
    ring
  rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, show (∑ i, α i ^ d / D i) = _ from
      sum_pow_div_derivative hinj hc hdm,
    show (∑ i, α i ^ (d - 1) / D i) = _ from
      sum_pow_div_derivative hinj hc (show d - 1 < m by omega),
    ite_eq_right (show m - 1 ≠ d - 1 by omega)]
  split <;> simp

include hinj hf in
/-- The reduction of a single power by the trinomial gives the recurrence
for all subsequent sums, including the exponent m. -/
theorem sum_pow_trinomial_add (d : ℕ) :
    (∑ i, α i ^ (m + d)) = (∑ i, α i ^ (d + 1)) - c * ∑ i, α i ^ d := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, trinomial_pow_root hinj hf, pow_succ', sub_mul]

include hinj hc hf in
/-- In the range needed for the trace moments, the only possible nonzero
power sums are at exponents zero, m-1, and m. -/
theorem sum_pow_trinomial (hm : 2 ≤ m) (hd : d ≤ 2 * m - 3) :
    (∑ i, α i ^ d) = if d = 0 then (m : F) else if d = m - 1 then (m : F) - 1
      else if d = m then -c * (m : F) else 0 := by
  by_cases h0 : d = 0
  · subst d
    simp [hc]
  rw [ite_eq_right h0]
  by_cases hlt : d < m
  · rw [sum_pow_trinomial_lt hinj hc hf (by omega) hlt, ite_eq_right (show d ≠ m by omega)]
    exact if_congr eq_comm rfl rfl
  rw [ite_eq_right (show d ≠ m - 1 by omega)]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlt)
  rw [sum_pow_trinomial_add hinj hf,
    sum_pow_trinomial_lt hinj hc hf (by omega : 0 < r + 1) (by omega),
    ite_eq_right (show m - 1 ≠ r + 1 by omega)]
  by_cases hr : r = 0
  · subst r
    simp [hc]
  · rw [sum_pow_trinomial_lt hinj hc hf (by omega : 0 < r) (by omega),
      ite_eq_right (show m - 1 ≠ r by omega), ite_eq_right (show m + r ≠ m by omega)]
    simp

end RootSubsetFields

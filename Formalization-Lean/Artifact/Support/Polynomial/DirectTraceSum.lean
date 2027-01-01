import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Evaluating moments by power sums and subtraction -/

namespace RSFBase

variable {ι R : Type*} [CommRing R] {k m : ℕ}

/-- A reduced polynomial in a single coordinate, given by its m coefficients. -/
def momentEval (C : Fin m → R) (y : R) : R := ∑ q, C q * y ^ q.val

/-- The direct formula. Each term first includes every possible replacement,
then subtracts the contributions of the original tuple entries. -/
def directTraceSum (η : ℕ → R) (x : Fin k → R) (C : Fin k → Fin m → R) (a b : ℕ) : R :=
  ∑ r, x r ^ a * ((∑ q, η (q.val + b) * C r q) -
    ∑ t, x t ^ b * momentEval (C r) (x t))

variable [Fintype ι] {η : ℕ → R} {β : ι → R} {b : ℕ}

/-- Only the indicated m consecutive power sums are needed. -/
theorem sum_powerSum_mul_eq (C : Fin m → R)
    (hη : ∀ q : Fin m, η (q.val + b) = ∑ i, β i ^ (q.val + b)) :
    (∑ q, η (q.val + b) * C q) = ∑ i, β i ^ b * momentEval C (β i) := by
  simp_rw [hη, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentEval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [pow_add]; ring

/-- Repeated-coordinate rows need no distinctness assumption if the
polynomials vanish at each labelled value, as happens after alternation. -/
theorem directTraceSum_eq_zero_of_vanishing (t : Fin k → ι) (C : Fin k → Fin m → R) (a : ℕ)
    (hη : ∀ q : Fin m, η (q.val + b) = ∑ i, β i ^ (q.val + b))
    (hC : ∀ r i, momentEval (C r) (β i) = 0) :
    directTraceSum η (β ∘ t) C a b = 0 := by
  unfold directTraceSum
  simp_rw [sum_powerSum_mul_eq _ hη, Function.comp_apply, hC]
  simp

variable [DecidableEq ι]

/-- For a tuple ordering U, the subtracted contributions cancel precisely the
labels in U. No condition on the polynomial at the inside nodes is needed. -/
theorem directTraceSum_eq_complement (U : Finset ι) (t : Fin k ≃ ↑U)
    (C : Fin k → Fin m → R) (a : ℕ) (Δ : R) (v : (↑U × ↑(Uᶜ : Finset ι)) → R)
    (hη : ∀ q : Fin m, η (q.val + b) = ∑ i, β i ^ (q.val + b))
    (hC : ∀ r (l : (Uᶜ : Finset ι)), momentEval (C r) (β l) = Δ * v (t r, l)) :
    directTraceSum η (fun r => β (t r)) C a b =
      Δ * ∑ p, β p.1 ^ a * β p.2 ^ b * v p := by
  rw [directTraceSum, Fintype.sum_prod_type, ← t.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let f : ι → R := fun i => β i ^ b * momentEval (C r) (β i)
  have hinside : (∑ s, f (t s)) = ∑ i ∈ U, f i :=
    (t.sum_comp (fun i => f i.val)).trans (Finset.sum_coe_sort U f)
  rw [sum_powerSum_mul_eq _ hη]
  change β (t r) ^ a * ((∑ i, f i) - ∑ s, f (t s)) = _
  rw [hinside, ← Finset.sum_add_sum_compl U f, add_sub_cancel_left,
    ← Finset.sum_coe_sort Uᶜ f, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only [f]
  rw [hC]
  ring

variable {S : Type*} [CommRing S]

theorem map_momentEval (σ : R →+* S) (C : Fin m → R) (y : R) :
    σ (momentEval C y) = momentEval (fun q => σ (C q)) (σ y) := by
  simp only [momentEval, map_sum, map_mul, map_pow]

/-- Specializing variables or reducing modulo an integer commutes with
the entire direct computation. -/
theorem map_directTraceSum (σ : R →+* S) (η : ℕ → R) (x : Fin k → R)
    (C : Fin k → Fin m → R) (a b : ℕ) :
    σ (directTraceSum η x C a b) =
      directTraceSum (σ ∘ η) (σ ∘ x) (fun r q => σ (C r q)) a b := by
  simp only [directTraceSum, map_sum, map_mul, map_pow, map_sub, map_momentEval,
    Function.comp_apply]

end RSFBase

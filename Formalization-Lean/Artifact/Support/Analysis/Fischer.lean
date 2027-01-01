import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Fischer norm of a product of complex linear forms

Monomials are orthogonal, and the square of their norm is the product of
their exponent factorials. Multiplication and differentiation are adjoint.
-/

noncomputable section
namespace RSFBase.Fischer

open MvPolynomial ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- Factorial weight of a monomial. -/
def weight (d : ι →₀ ℕ) : ℕ := ∏ i, (d i).factorial

theorem weight_add_single (d : ι →₀ ℕ) (i : ι) :
    weight (d + Finsupp.single i 1) = (d i + 1) * weight d := by
  classical
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (d j).factorial) (Finset.mem_univ i)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]

/-- The squared Fischer norm. -/
def normSq (p : MvPolynomial ι ℂ) : ℝ :=
  ∑ d ∈ p.support, ‖coeff d p‖ ^ 2 * (weight d : ℝ)

theorem normSq_nonneg (p : MvPolynomial ι ℂ) : 0 ≤ normSq p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem normSq_one : normSq (1 : MvPolynomial ι ℂ) = 1 := by
  simp [normSq, weight]

/-- The Fischer pairing, linear in its first argument. -/
def pairing (p q : MvPolynomial ι ℂ) : ℂ :=
  ∑ d ∈ p.support, coeff d p * conj (coeff d q) * (weight d : ℂ)

theorem pairing_self (p : MvPolynomial ι ℂ) : pairing p p = (normSq p : ℂ) := by
  simp [pairing, normSq, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem pairing_monomial (d : ι →₀ ℕ) (c : ℂ) (q : MvPolynomial ι ℂ) :
    pairing (monomial d c) q = c * conj (coeff d q) * (weight d : ℂ) := by
  classical
  by_cases hc : c = 0
  · simp [hc, pairing]
  · simp [pairing, support_monomial, hc, coeff_monomial]

private theorem pairing_eq_sum (p q : MvPolynomial ι ℂ) {s : Finset (ι →₀ ℕ)}
    (h : p.support ⊆ s) :
    pairing p q = ∑ d ∈ s, coeff d p * conj (coeff d q) * (weight d : ℂ) := by
  apply Finset.sum_subset h
  intro d _ hd
  simp [show coeff d p = 0 by simpa [mem_support_iff] using hd]

theorem pairing_conj (p q : MvPolynomial ι ℂ) : pairing p q = conj (pairing q p) := by
  classical
  rw [pairing_eq_sum _ _ (Finset.subset_union_left (s₂ := q.support)),
    pairing_eq_sum q _ (Finset.subset_union_right (s₁ := p.support)), map_sum]
  exact Finset.sum_congr rfl fun d _ => by simp [mul_comm]

theorem pairing_add_right (p q r : MvPolynomial ι ℂ) :
    pairing p (q + r) = pairing p q + pairing p r := by
  simp [pairing, mul_add, add_mul, Finset.sum_add_distrib]

theorem pairing_add_left (p q r : MvPolynomial ι ℂ) :
    pairing (p + q) r = pairing p r + pairing q r := by
  rw [pairing_conj, pairing_add_right, map_add, ← pairing_conj, ← pairing_conj]

theorem pairing_C_mul_right (c : ℂ) (p q : MvPolynomial ι ℂ) :
    pairing p (C c * q) = conj c * pairing p q := by
  rw [pairing, pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [coeff_C_mul, map_mul]; ring

theorem pairing_C_mul_left (c : ℂ) (p q : MvPolynomial ι ℂ) :
    pairing (C c * p) q = c * pairing p q := by
  rw [pairing_conj, pairing_C_mul_right, map_mul, starRingEnd_self_apply, ← pairing_conj]

theorem pairing_sum_right {κ : Type*} (s : Finset κ) (p : MvPolynomial ι ℂ)
    (q : κ → MvPolynomial ι ℂ) :
    pairing p (∑ j ∈ s, q j) = ∑ j ∈ s, pairing p (q j) := by
  simp only [pairing, coeff_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem pairing_sum_left {κ : Type*} (s : Finset κ) (p : κ → MvPolynomial ι ℂ)
    (q : MvPolynomial ι ℂ) :
    pairing (∑ j ∈ s, p j) q = ∑ j ∈ s, pairing (p j) q := by
  rw [pairing_conj, pairing_sum_right, map_sum]
  exact Finset.sum_congr rfl fun j _ => (pairing_conj _ _).symm

/-- The partial derivative is adjoint to multiplication by the variable. -/
theorem pairing_X_mul (i : ι) (p q : MvPolynomial ι ℂ) :
    pairing (X i * p) q = pairing p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [mul_comm, ← pow_one (X i), ← monomial_add_single, pairing_monomial,
      pairing_monomial, coeff_pderiv, weight_add_single]
    simp only [map_mul, map_add, map_natCast, map_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  | add p r hp hr => rw [mul_add, pairing_add_left, pairing_add_left, hp, hr]


/-- The linear form with coefficient vector v. -/
def linearForm (v : ι → ℂ) : MvPolynomial ι ℂ := ∑ i, C (v i) * X i

/-- The directional derivative with conjugate coefficient vector. -/
def derivative (v : ι → ℂ) (p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (conj (v i)) * pderiv i p

theorem pairing_linearForm_mul (v : ι → ℂ) (p q : MvPolynomial ι ℂ) :
    pairing (linearForm v * p) q = pairing p (derivative v q) := by
  simp only [linearForm, derivative, Finset.sum_mul, mul_assoc, pairing_sum_left,
    pairing_sum_right, pairing_C_mul_left, pairing_C_mul_right, starRingEnd_self_apply,
    pairing_X_mul]

theorem pderiv_linearForm (v : ι → ℂ) (i : ι) : pderiv i (linearForm v) = C (v i) := by
  rw [linearForm, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · exact fun j _ hji => by rw [pderiv_C_mul, pderiv_X_of_ne hji, mul_zero]

theorem derivative_linearForm_mul (v : ι → ℂ) (p : MvPolynomial ι ℂ) :
    derivative v (linearForm v * p) =
      C ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) * p + linearForm v * derivative v p := by
  simp only [derivative, pderiv_mul, pderiv_linearForm, mul_add, Finset.sum_add_distrib,
    Complex.ofReal_sum, Complex.ofReal_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← map_mul, Complex.conj_mul']
  · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The exact Fischer norm identity, including the nonnegative remainder. -/
theorem normSq_linearForm_mul (v : ι → ℂ) (p : MvPolynomial ι ℂ) :
    normSq (linearForm v * p) =
      (∑ i, ‖v i‖ ^ 2) * normSq p + normSq (derivative v p) := by
  apply Complex.ofReal_injective
  rw [← pairing_self, pairing_linearForm_mul, derivative_linearForm_mul, pairing_add_right,
    pairing_C_mul_right, Complex.conj_ofReal, pairing_self,
    pairing_conj p (linearForm v * _), pairing_linearForm_mul, pairing_self,
    Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul]

theorem le_normSq_linearForm_mul (v : ι → ℂ) (p : MvPolynomial ι ℂ) :
    (∑ i, ‖v i‖ ^ 2) * normSq p ≤ normSq (linearForm v * p) := by
  rw [normSq_linearForm_mul]
  exact le_add_of_nonneg_right (normSq_nonneg _)

/-- The squared norm of a product dominates the product of the squared norms
of the coefficient vectors. The vectors may repeat. -/
theorem prod_le_normSq_prod_linearForm {κ : Type*} (s : Finset κ) (v : κ → ι → ℂ) :
    (∏ j ∈ s, ∑ i, ‖v j i‖ ^ 2) ≤ normSq (∏ j ∈ s, linearForm (v j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normSq_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (le_normSq_linearForm_mul _ _)

end RSFBase.Fischer

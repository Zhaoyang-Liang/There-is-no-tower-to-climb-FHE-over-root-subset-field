import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Basic

/-! # Squared Euclidean norm of the coefficients of a multivariate polynomial -/

noncomputable section
namespace RSFBase

open MvPolynomial

variable {ι : Type*}

/-- The squared Euclidean norm of the full coefficient array. -/
def coeffNormSq (P : MvPolynomial ι ℂ) : ℝ :=
  ∑ d ∈ P.support, ‖coeff d P‖ ^ 2

theorem coeffNormSq_nonneg (P : MvPolynomial ι ℂ) : 0 ≤ coeffNormSq P :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem coeffNormSq_zero : coeffNormSq (0 : MvPolynomial ι ℂ) = 0 := by
  simp [coeffNormSq]

@[simp] theorem coeffNormSq_one : coeffNormSq (1 : MvPolynomial ι ℂ) = 1 := by
  simp [coeffNormSq]

@[simp] theorem coeffNormSq_neg (P : MvPolynomial ι ℂ) : coeffNormSq (-P) = coeffNormSq P := by
  simp [coeffNormSq]

/-- Zero coefficients may be included freely in the summation. -/
theorem coeffNormSq_eq_sum (P : MvPolynomial ι ℂ) {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : coeffNormSq P = ∑ d ∈ s, ‖coeff d P‖ ^ 2 := by
  apply Finset.sum_subset h
  intro d _ hd
  rw [notMem_support_iff.mp hd]
  simp

@[simp] theorem coeffNormSq_monomial (d : ι →₀ ℕ) (c : ℂ) :
    coeffNormSq (monomial d c) = ‖c‖ ^ 2 := by
  classical
  rw [coeffNormSq_eq_sum _ support_monomial_subset]
  simp

theorem coeffNormSq_C_mul (c : ℂ) (P : MvPolynomial ι ℂ) :
    coeffNormSq (C c * P) = ‖c‖ ^ 2 * coeffNormSq P := by
  have hs : (C c * P).support ⊆ P.support := by
    rw [← smul_eq_C_mul]
    exact support_smul
  rw [coeffNormSq_eq_sum _ hs, coeffNormSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_C_mul, norm_mul, mul_pow]

@[simp] theorem coeffNormSq_X_mul (i : ι) (P : MvPolynomial ι ℂ) :
    coeffNormSq (X i * P) = coeffNormSq P := by
  rw [coeffNormSq, support_X_mul, Finset.sum_map, coeffNormSq]
  exact Finset.sum_congr rfl fun d _ => by
    change ‖coeff (Finsupp.single i 1 + d) (X i * P)‖ ^ 2 = _
    rw [coeff_X_mul]

@[simp] theorem coeffNormSq_X_pow_mul (i : ι) (n : ℕ) (P : MvPolynomial ι ℂ) :
    coeffNormSq (X i ^ n * P) = coeffNormSq P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, coeffNormSq_X_mul, ih]

/-- Disjoint monomial supports are orthogonal. -/
theorem coeffNormSq_add_of_disjoint {P Q : MvPolynomial ι ℂ}
    (h : Disjoint P.support Q.support) :
    coeffNormSq (P + Q) = coeffNormSq P + coeffNormSq Q := by
  classical
  rw [coeffNormSq_eq_sum _ support_add, Finset.sum_union h, coeffNormSq, coeffNormSq]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [coeff_add, notMem_support_iff.mp (Finset.disjoint_left.mp h hd), add_zero]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [coeff_add, notMem_support_iff.mp (Finset.disjoint_right.mp h hd), zero_add]

theorem coeffNormSq_sub_of_disjoint {P Q : MvPolynomial ι ℂ}
    (h : Disjoint P.support Q.support) :
    coeffNormSq (P - Q) = coeffNormSq P + coeffNormSq Q := by
  rw [sub_eq_add_neg, coeffNormSq_add_of_disjoint (by simpa using h), coeffNormSq_neg]

/-- The squared norm of a sum with pairwise disjoint supports is additive. -/
theorem coeffNormSq_sum_of_disjoint {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℂ)
    (h : Set.Pairwise (↑s) fun i j => Disjoint (f i).support (f j).support) :
    coeffNormSq (∑ i ∈ s, f i) = ∑ i ∈ s, coeffNormSq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd : Disjoint (f i).support (∑ j ∈ s, f j).support := by
      refine Finset.disjoint_left.mpr fun d hdi hd => ?_
      obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp (support_sum hd)
      have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      exact Finset.disjoint_left.mp (h (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hj) hij) hdi hdj
    rw [Finset.sum_insert hi, Finset.sum_insert hi, coeffNormSq_add_of_disjoint hd,
      ih (h.mono (by exact_mod_cast Finset.subset_insert i s))]

end RSFBase

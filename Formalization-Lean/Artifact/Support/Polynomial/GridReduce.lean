import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Reduction in each variable modulo a monic polynomial

Reduce every univariate power in each monomial separately. This keeps the
coefficients integral and preserves evaluation at any tuple of roots,
including tuples with repeated entries.
-/

noncomputable section
namespace RSFBase
open Polynomial

variable {k : ℕ} {f : ℤ[X]}

/-- Replace each power of each variable by its remainder modulo f. -/
def gridReduce {R : Type*} [CommRing R] (f : R[X]) (p : MvPolynomial (Fin k) R) : MvPolynomial (Fin k) R :=
  ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) *
    ∏ j : Fin k, Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) R) (X ^ d j %ₘ f)

/-- A polynomial substituted at one variable does not use any other variable. -/
theorem degreeOf_aeval_X_le (p : ℤ[X]) (i j : Fin k) :
    MvPolynomial.degreeOf i (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) ℤ) p) ≤
      if i = j then p.natDegree else 0 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, map_sum]
  apply (MvPolynomial.degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun r hr => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
  apply (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
  by_cases hij : i = j
  · subst j
    rw [MvPolynomial.degreeOf_X_self_pow, ite_eq_left rfl]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  · rw [MvPolynomial.degreeOf_X_pow_of_ne _ hij]
    exact Nat.zero_le _

/-- The result has individual degree strictly below the degree of f. -/
theorem degreeOf_gridReduce (hf : f.Monic) (hf0 : 0 < f.natDegree)
    (p : MvPolynomial (Fin k) ℤ) (i : Fin k) :
    MvPolynomial.degreeOf i (gridReduce f p) < f.natDegree := by
  have hf1 : f ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hf0
    exact (Nat.lt_irrefl _ hf0)
  refine lt_of_le_of_lt (b := f.natDegree - 1) ?_ (by omega)
  unfold gridReduce
  apply (MvPolynomial.degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun d _ => ?_
  apply (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
  apply (MvPolynomial.degreeOf_prod_le _ _ _).trans
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · apply (degreeOf_aeval_X_le _ i i).trans
    rw [ite_eq_left rfl]
    exact Nat.le_sub_one_of_lt (natDegree_modByMonic_lt _ hf hf1)
  · intro j _ hji
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_aeval_X_le _ i j).trans
    rw [ite_eq_right hji.symm]

/-- Evaluating on the entire root grid is unchanged under reduction. -/
theorem aeval_gridReduce {L : Type*} [CommRing L] (_hf : f.Monic)
    (p : MvPolynomial (Fin k) ℤ) (v : Fin k → L)
    (hv : ∀ i, Polynomial.aeval (v i) f = 0) :
    MvPolynomial.aeval v (gridReduce f p) = MvPolynomial.aeval v p := by
  conv_rhs => rw [p.as_sum, map_sum]
  rw [gridReduce, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, MvPolynomial.aeval_C, map_prod, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero (v i))]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
    Polynomial.aeval_modByMonic_eq_self_of_root (hv i), map_pow, Polynomial.aeval_X]

/-- Reduction fixes every polynomial already inside the degree box. -/
theorem gridReduce_eq_self (hf : f.Monic) (p : MvPolynomial (Fin k) ℤ)
    (hp : ∀ i, MvPolynomial.degreeOf i p < f.natDegree) : gridReduce f p = p := by
  conv_rhs => rw [p.as_sum]
  rw [gridReduce]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hd) (hp i)
  have hdeg : (X ^ d i : ℤ[X]).degree < f.degree := by
    rw [degree_X_pow, degree_eq_natDegree hf.ne_zero]
    exact_mod_cast hi
  rw [(modByMonic_eq_self_iff hf).mpr hdeg, map_pow, Polynomial.aeval_X]

theorem gridReduce_idempotent (hf : f.Monic) (hf0 : 0 < f.natDegree)
    (p : MvPolynomial (Fin k) ℤ) : gridReduce f (gridReduce f p) = gridReduce f p :=
  gridReduce_eq_self hf _ (degreeOf_gridReduce hf hf0 p)

end RSFBase

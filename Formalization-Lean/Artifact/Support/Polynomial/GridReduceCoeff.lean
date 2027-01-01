import Artifact.Support.Polynomial.GridReduceLinear

/-! # Coefficients of integer polynomials after reduction in every variable -/

noncomputable section
namespace RSFBase
open MvPolynomial
open scoped Polynomial

variable {k n : ℕ}
local notation "P" => MvPolynomial (Fin k) ℤ

/-- Convert a tuple of bounded exponents to a monomial index. -/
def gridExponent (t : Fin k → Fin n) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (t i).val

@[simp] theorem gridExponent_apply (t : Fin k → Fin n) (i : Fin k) :
    gridExponent t i = (t i).val := rfl

theorem gridExponent_injective : Function.Injective (@gridExponent k n) := by
  intro a b h
  exact funext fun i => Fin.ext (congrArg (fun d : Fin k →₀ ℕ => d i) h)

/-- The coefficient of a product in distinct variables is the product of the
corresponding univariate coefficients. -/
theorem coeff_prod_aeval_X {R : Type*} [CommSemiring R] (p : Fin k → R[X])
    (d : Fin k →₀ ℕ) :
    coeff d (∏ i, Polynomial.aeval (X i : MvPolynomial (Fin k) R) (p i)) =
      ∏ i, (p i).coeff (d i) := by
  let N := (Finset.univ.sup fun i => max (p i).natDegree (d i)) + 1
  have hn (i : Fin k) : (p i).natDegree < N ∧ d i < N := by
    have h : max (p i).natDegree (d i) < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j => max (p j).natDegree (d j)) (Finset.mem_univ i))
    exact max_lt_iff.mp h
  have hexp (i : Fin k) : Polynomial.aeval (X i : MvPolynomial (Fin k) R) (p i) =
      ∑ j : Fin N, C ((p i).coeff j.val) * X i ^ j.val := by
    conv_lhs => rw [(p i).as_sum_range_C_mul_X_pow' (hn i).1, map_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => (C ((p i).coeff j) : MvPolynomial (Fin k) R) * X i ^ j)]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, algebraMap_eq]
  have hprod (t : Fin k → Fin N) :
      (∏ i, C ((p i).coeff (t i).val) * (X i : MvPolynomial (Fin k) R) ^ (t i).val) =
        monomial (gridExponent t) (∏ i, (p i).coeff (t i).val) := by
    rw [Finset.prod_mul_distrib, ← map_prod, monomial_eq, Finsupp.prod_fintype _ _
      (fun _ => pow_zero _)]
    rfl
  let u : Fin k → Fin N := fun i => ⟨d i, (hn i).2⟩
  have hu : gridExponent u = d := Finsupp.ext fun _ => rfl
  simp_rw [hexp]
  rw [Fintype.prod_sum (κ := fun _ => Fin N), coeff_sum,
    Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · rw [hprod, coeff_monomial, ite_eq_left hu]
  · intro t _ ht
    rw [hprod, coeff_monomial, ite_eq_right (fun he => ht (gridExponent_injective (he.trans hu.symm)))]

/-- Exact coefficient contributed by one monomial under coordinate reduction. -/
theorem coeff_gridReduce_monomial (f : ℤ[X]) (a d : Fin k →₀ ℕ) (c : ℤ) :
    coeff d (gridReduce f (monomial a c)) =
      c * ∏ i, (Polynomial.X ^ a i %ₘ f).coeff (d i) := by
  rw [gridReduce_monomial, coeff_C_mul, gridMonomial, coeff_prod_aeval_X]

/-- Sum over the actual support of Q. -/
theorem coeff_gridReduce_monomial_mul (f : ℤ[X]) (a d : Fin k →₀ ℕ) (c : ℤ) (Q : P) :
    coeff d (gridReduce f (monomial a c * Q)) =
      ∑ t ∈ Q.support, (c * coeff t Q) *
        ∏ i, (Polynomial.X ^ (a i + t i) %ₘ f).coeff (d i) := by
  conv_lhs => rw [Q.as_sum, Finset.mul_sum, gridReduce_sum, coeff_sum]
  simp only [MvPolynomial.monomial_mul_monomial, coeff_gridReduce_monomial, Finsupp.add_apply]

/-- Extend the coefficient sum to the entire box, using zero coefficients
off the support. This lets the absolute weight bound factor across axes. -/
theorem coeff_gridReduce_monomial_mul_box (f : ℤ[X]) (a d : Fin k →₀ ℕ)
    (c : ℤ) (Q : P) {D : ℕ} (hQ : ∀ i, degreeOf i Q ≤ D) :
    coeff d (gridReduce f (monomial a c * Q)) =
      ∑ t : Fin k → Fin (D + 1), (c * coeff (gridExponent t) Q) *
        ∏ i, (Polynomial.X ^ (a i + (t i).val) %ₘ f).coeff (d i) := by
  have hs : Q.support ⊆ Finset.univ.image (@gridExponent k (D + 1)) := by
    intro t ht
    let u : Fin k → Fin (D + 1) :=
      fun i => ⟨t i, Nat.lt_succ_of_le ((monomial_le_degreeOf i ht).trans (hQ i))⟩
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩
  rw [coeff_gridReduce_monomial_mul, Finset.sum_subset hs, Finset.sum_image gridExponent_injective.injOn]
  · rfl
  · intro t _ ht
    rw [notMem_support_iff.mp ht, mul_zero, zero_mul]

end RSFBase

import Artifact.Support.Polynomial.GridReduceCoeff
import Artifact.Support.LinearAlgebra.GridNTT

/-! # Coefficients of coordinatewise reduced products -/

noncomputable section
namespace RSFBase
open MvPolynomial
open scoped Polynomial

variable {m k : ℕ}

/-- Contribution of a product of two powers to a specified output exponent. -/
def reductionEntry (f : ℤ[X]) (a b c : Fin m) : ℤ :=
  (Polynomial.X ^ (a.val + b.val) %ₘ f).coeff c.val

/-- Coefficient multiplication followed by reduction modulo f on every axis. -/
def boxConvolution (f : ℤ[X]) (A K : (Fin k → Fin m) → ℤ) (x : Fin k → Fin m) : ℤ :=
  ∑ q : (Fin k → Fin m) × (Fin k → Fin m),
    A q.1 * K q.2 * ∏ i, reductionEntry f (q.1 i) (q.2 i) (x i)

/-- The coefficient formula applies before any assumption on the roots of f. -/
theorem gridCoeffs_gridReduce_mul (f : ℤ[X]) (P Q : MvPolynomial (Fin k) ℤ)
    (hP : ∀ i, degreeOf i P < m) (hQ : ∀ i, degreeOf i Q < m) :
    gridCoeffs m (gridReduce f (P * Q)) = boxConvolution f (gridCoeffs m P) (gridCoeffs m Q) := by
  funext x
  conv_lhs =>
    rw [← gridPolynomial_gridCoeffs m P hP, ← gridPolynomial_gridCoeffs m Q hQ,
      gridPolynomial, gridPolynomial, Finset.sum_mul, gridReduce_sum, gridCoeffs, coeff_sum]
  rw [boxConvolution, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, gridReduce_sum, coeff_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monomial_mul_monomial, coeff_gridReduce_monomial]
  rfl

theorem boxConvolution_add_left (f : ℤ[X])
    (A B K : (Fin k → Fin m) → ℤ) (x : Fin k → Fin m) :
    boxConvolution f (A + B) K x = boxConvolution f A K x + boxConvolution f B K x := by
  simp only [boxConvolution, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem boxConvolution_neg_left (f : ℤ[X]) (A K : (Fin k → Fin m) → ℤ) (x : Fin k → Fin m) :
    boxConvolution f (-A) K x = -boxConvolution f A K x := by
  simp only [boxConvolution, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- The same modulus is used on each axis. When the second factor is symmetric,
a coordinate permutation on the result can be applied to the first factor alone. -/
theorem boxConvolution_perm (f : ℤ[X]) (A K : (Fin k → Fin m) → ℤ) (x : Fin k → Fin m)
    (σ : Equiv.Perm (Fin k)) (hK : ∀ u, K (u ∘ σ) = K u) :
    boxConvolution f A K (x ∘ σ) = boxConvolution f (fun u => A (u ∘ σ)) K x := by
  let e := σ.symm.arrowCongr (Equiv.refl (Fin m))
  symm
  apply Fintype.sum_equiv (Equiv.prodCongr e e)
  rintro ⟨u,v⟩
  change A (u ∘ σ) * K v * (∏ i, reductionEntry f (u i) (v i) (x i)) =
    A (u ∘ σ) * K (v ∘ σ) * ∏ i, reductionEntry f (u (σ i)) (v (σ i)) (x (σ i))
  rw [hK, Equiv.prod_comp σ (fun i => reductionEntry f (u i) (v i) (x i))]

end RSFBase

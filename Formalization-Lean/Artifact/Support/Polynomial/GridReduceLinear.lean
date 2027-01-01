import Artifact.Support.Polynomial.GridReduce
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Linearity and monomial formulas for coordinatewise reduction -/

noncomputable section
namespace RSFBase
open MvPolynomial
open scoped Polynomial

variable {k : ℕ}
local notation "P" => MvPolynomial (Fin k) ℤ

/-- The product of the coordinate remainders of a monomial. -/
def gridMonomial (f : ℤ[X]) (a : Fin k →₀ ℕ) : P :=
  ∏ i, Polynomial.aeval (X i : P) (Polynomial.X ^ a i %ₘ f)

/-- Reduction extended linearly from the monomial basis. -/
def gridReduceLinear (f : ℤ[X]) : P →ₗ[ℤ] P :=
  (basisMonomials (Fin k) ℤ).constr ℤ (gridMonomial f)

theorem gridReduceLinear_apply (f : ℤ[X]) (p : P) : gridReduceLinear f p = gridReduce f p := by
  rw [gridReduceLinear, Module.Basis.constr_apply]
  simp only [Finsupp.sum, smul_eq_C_mul, gridMonomial, gridReduce]
  rfl

theorem gridReduce_add (f : ℤ[X]) (p q : P) :
    gridReduce f (p + q) = gridReduce f p + gridReduce f q := by
  simp only [← gridReduceLinear_apply, map_add]

theorem gridReduce_sum {ι : Type*} (f : ℤ[X]) (s : Finset ι) (p : ι → P) :
    gridReduce f (∑ i ∈ s, p i) = ∑ i ∈ s, gridReduce f (p i) := by
  simp only [← gridReduceLinear_apply, map_sum]

theorem gridReduce_C_mul (f : ℤ[X]) (c : ℤ) (p : P) :
    gridReduce f (C c * p) = C c * gridReduce f p := by
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, ← gridReduceLinear_apply, map_smul, gridReduceLinear_apply]

theorem gridReduce_monomial (f : ℤ[X]) (a : Fin k →₀ ℕ) (c : ℤ) :
    gridReduce f (monomial a c) = C c * gridMonomial f a := by
  have h : gridReduce f (monomial a 1) = gridMonomial f a := by
    rw [← gridReduceLinear_apply, gridReduceLinear]
    exact Module.Basis.constr_basis (basisMonomials (Fin k) ℤ) ℤ (gridMonomial f) a
  rw [← h, ← gridReduce_C_mul, C_mul_monomial, mul_one]

end RSFBase

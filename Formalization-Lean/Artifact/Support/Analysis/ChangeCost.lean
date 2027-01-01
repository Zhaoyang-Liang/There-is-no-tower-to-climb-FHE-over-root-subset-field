import Artifact.Support.LinearAlgebra.VandermondeCost
import Artifact.Support.Analysis.CoefficientCost
import Artifact.Support.Combinatorics.ChooseBounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Operation counts for a change of basis by Vandermonde multiplication -/

namespace RSFBase
open Matrix MvPolynomial Set

variable {k m : ℕ} (h : k ≤ m)
    (R : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℂ)
    (hpoly : ∀ u, (vandermonde (X : Fin k → MvPolynomial (Fin k) ℂ)).det *
      monomialCombination h u = alternantCombination h (R *ᵥ u))
include hpoly

/-- The forward pass copies the entries to monomials and extracts the
sorted alternant coefficients. All additions occur in the difference passes. -/
theorem changeCost_forward :
    AddCost (k.choose 2 * m ^ k) (fun i u => u i) (fun i u => (R *ᵥ u) i) := by
  let X₀ := powersetCard (Fin m) k → ℂ
  have h₁ := coeffArray_monomial_cost h (id : X₀ → X₀)
  have h₂ := coeffArray_vandermonde_cost m (monomialCombination (R := ℂ) h)
  simp_rw [hpoly] at h₂
  have h₃ := coeffArray_alternant_inverse_cost h (fun u => R *ᵥ u)
  simpa only [Nat.zero_add, Nat.add_zero, id_eq] using (h₁.trans h₂).trans h₃

/-- Reading the signed alternant array needs at most one negation per input.
All other operations come from partial summation on the coefficient arrays. -/
theorem changeCost_inverse (hR : IsUnit R.det) :
    AddCost (m.choose k + k.choose 2 * m ^ k) (fun i u => u i) (fun i u => (R⁻¹ *ᵥ u) i) := by
  let X₀ := powersetCard (Fin m) k → ℂ
  have h₁ := coeffArray_alternant_cost_choose h (id : X₀ → X₀)
  have h₂ := coeffArray_vandermonde_inverse_cost h (fun u => monomialCombination h (R⁻¹ *ᵥ u))
    (fun u => degreeOf_monomialCombination_le h _)
  simp_rw [hpoly, mulVec_mulVec, mul_nonsing_inv R hR, one_mulVec] at h₂
  have h₃ := coeffArray_monomial_inverse_cost h (fun u => R⁻¹ *ᵥ u)
  simpa only [Nat.add_zero, id_eq] using (h₁.trans h₂).trans h₃

/-- Both straight-line programs have a linear bound in the number of basis
vectors. The constant depends only on the tuple size. -/
theorem changeCost_linear (hR : IsUnit R.det) :
    let n := (1 + k.choose 2 * k ^ k) * m.choose k
    AddCost n (fun i u => u i) (fun i u => (R *ᵥ u) i) ∧
    AddCost n (fun i u => u i) (fun i u => (R⁻¹ *ᵥ u) i) := by
  intro n
  have hc : m.choose k + k.choose 2 * m ^ k ≤ n := by
    rw [show n = (1 + k.choose 2 * k ^ k) * m.choose k from rfl,
      Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (pow_le_pow_mul_choose h)) _
  exact ⟨(changeCost_forward h R hpoly).weaken ((Nat.le_add_left _ _).trans hc),
    (changeCost_inverse h R hpoly hR).weaken hc⟩

end RSFBase

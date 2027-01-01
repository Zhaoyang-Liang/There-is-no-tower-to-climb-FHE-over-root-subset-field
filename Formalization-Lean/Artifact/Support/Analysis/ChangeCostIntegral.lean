import Artifact.Support.LinearAlgebra.AddCostIntegral
import Artifact.Support.Analysis.ChangeCost

/-! # Integral operation counts for Vandermonde changes of basis -/

namespace RSFBase
open Matrix MvPolynomial Set

variable {k m : ℕ} (h : k ≤ m)
    (R : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℤ)
    (hpoly : ∀ u, (vandermonde (X : Fin k → MvPolynomial (Fin k) ℂ)).det *
      monomialCombination h u = alternantCombination h (R.map (algebraMap ℤ ℂ) *ᵥ u))
include hpoly

/-- The integer matrix and its integer inverse both satisfy the linear
operation bound obtained from their complex polynomial identity. -/
theorem changeCost_linear_int (hR : IsUnit R) :
    let n := (1 + k.choose 2 * k ^ k) * m.choose k
    AddCost n (fun i u => u i) (fun i u => (R *ᵥ u) i) ∧
    AddCost n (fun i u => u i) (fun i u => (R⁻¹ *ᵥ u) i) := by
  have hC : IsUnit (R.map (algebraMap ℤ ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hR.map (algebraMap ℤ ℂ).mapMatrix)
  obtain ⟨hf, hi⟩ := changeCost_linear h _ hpoly hC
  exact ⟨AddCost.of_complex_mulVec R hf,
    AddCost.of_complex_inv_mulVec R ((Matrix.isUnit_iff_isUnit_det R).mp hR) hi⟩

/-- For arbitrary additive commutative groups, the integer coefficients
specify the desired outputs. The program uses only addition and subtraction. -/
theorem changeCost_linear_zsmul (hR : IsUnit R) (G : Type*) [AddCommGroup G] :
    let n := (1 + k.choose 2 * k ^ k) * m.choose k
    AddCost n (fun i u => u i)
      (fun j (u : powersetCard (Fin m) k → G) => ∑ i, R j i • u i) ∧
    AddCost n (fun i u => u i)
      (fun j (u : powersetCard (Fin m) k → G) => ∑ i, R⁻¹ j i • u i) := by
  obtain ⟨hf, hi⟩ := changeCost_linear_int h R hpoly hR
  exact ⟨AddCost.zsmul_of_int_mulVec G R hf, AddCost.zsmul_of_int_mulVec G R⁻¹ hi⟩

end RSFBase

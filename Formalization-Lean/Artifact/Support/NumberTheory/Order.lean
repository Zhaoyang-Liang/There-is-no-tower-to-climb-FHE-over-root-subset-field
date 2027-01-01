import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Dimension.Localization

/-! # Integral subalgebras of full rank in a number field -/

namespace RSFBase
open scoped NumberField

variable {K : Type*} [Field K]

/-- The inclusion of A into the field factors through its ring of integers,
and the resulting additive quotient is finite. -/
def IsOrderIn (A : Subalgebra ℤ K) : Prop :=
  ∃ i : A →ₐ[ℤ] 𝓞 K, (∀ a : A, (i a : K) = a.val) ∧
    Finite ((𝓞 K) ⧸ i.toLinearMap.range)

/-- A module-finite integer subalgebra with full fraction field is an order. -/
theorem isOrderIn_of_finite_of_fractionRing [NumberField K] (A : Subalgebra ℤ K)
    [Module.Finite ℤ A] [IsFractionRing A K] : IsOrderIn A := by
  have h : A ≤ integralClosure ℤ K := by
    intro x hx
    exact (Algebra.IsIntegral.isIntegral (R := ℤ) (⟨x, hx⟩ : A)).algebraMap (B := K)
  let i : A →ₐ[ℤ] 𝓞 K := Subalgebra.inclusion h
  refine ⟨i, fun _ => rfl, (Submodule.finiteQuotient_iff _).mpr ?_⟩
  have hi : Function.Injective i.toLinearMap := Subalgebra.inclusion_injective h
  rw [LinearMap.finrank_range_of_inj hi, NumberField.RingOfIntegers.rank,
    IsFractionRing.finrank_eq ℤ ℚ A K]

end RSFBase

import Artifact.Support.NumberTheory.Order
import Artifact.Support.RootSubsetFields.Elementary
import Artifact.Support.RootSubsetFields.Rational
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Integrality of elementary symmetric generators and finiteness of the coefficient ring -/

noncomputable section
namespace RootSubsetFields
open Polynomial

section
variable {ι E : Type*} [Field E] {α : ι → E} {T : Finset ι}

/-- Integrality of the selected roots suffices for integrality of every elementary
symmetric generator, over any commutative base ring. -/
theorem subsetESymm_isIntegral {R : Type*} [CommRing R] [Algebra R E]
    (h : ∀ i ∈ T, IsIntegral R (α i)) (j : ℕ) : IsIntegral R (subsetESymm α T j) := by
  rw [subsetESymm_eq_sum]
  refine IsIntegral.sum _ fun U hU => IsIntegral.prod _ fun i hi => ?_
  exact h i ((Finset.mem_powersetCard.mp hU).1 hi)

/-- The coefficient ring is module-finite over the integers whenever all selected
roots are integral. No hypotheses on the other roots are needed. -/
theorem coefficientRing_finite [CharZero E] (h : ∀ i ∈ T, IsIntegral ℤ (α i)) :
    Module.Finite ℤ (coefficientRing α T) := by
  rw [coefficientRing_eq_adjoin_esymm]
  apply Algebra.finite_adjoin_of_finite_of_isIntegral ((Set.finite_Icc 1 T.card).image _)
  rintro _ ⟨j, _, rfl⟩
  exact IntermediateField.coe_isIntegral_iff.mp (subsetESymm_isIntegral h j)

end

/-- A root in the splitting field of a monic integer polynomial, after scalar
extension to the rationals, is an algebraic integer. -/
theorem root_isIntegral_of_monic {p : ℤ[X]} (hp : p.Monic)
    (i : Roots (p.map (Int.castRingHom ℚ))) :
    IsIntegral ℤ (root (p.map (Int.castRingHom ℚ)) i) := by
  refine ⟨p, hp, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ]
  exact (Polynomial.mem_rootSet.mp i.property).2

/-- Finiteness of the coefficient ring of any root subset of a monic integer polynomial. -/
theorem coefficientRing_finite_of_monic {p : ℤ[X]} (hp : p.Monic)
    (T : Finset (Roots (p.map (Int.castRingHom ℚ)))) :
    Module.Finite ℤ (coefficientRing (root (p.map (Int.castRingHom ℚ))) T) :=
  coefficientRing_finite fun i _ => root_isIntegral_of_monic hp i

/-- The coefficient ring of a monic integer polynomial has finite additive index
in the ring of integers of the root-subset field. -/
theorem coefficientRing_isOrder_of_monic {p : ℤ[X]} (hp : p.Monic)
    (T : Finset (Roots (p.map (Int.castRingHom ℚ)))) :
    RSFBase.IsOrderIn (coefficientRing (root (p.map (Int.castRingHom ℚ))) T) := by
  let α := root (p.map (Int.castRingHom ℚ))
  let _ : Module.Finite ℤ (coefficientRing α T) := coefficientRing_finite_of_monic hp T
  let _ : IsFractionRing (coefficientRing α T) (subsetField ℚ α T) := coefficientRing_fraction α T
  let _ : NumberField (subsetField ℚ α T) := NumberField.mk
  exact RSFBase.isOrderIn_of_finite_of_fractionRing (coefficientRing α T)

end RootSubsetFields

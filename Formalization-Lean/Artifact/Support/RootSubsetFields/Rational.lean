import Mathlib.Algebra.Algebra.Hom.Rat
import Artifact.Support.RootSubsetFields.Primitive
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! # Root-subset fields of rational polynomials in their splitting fields -/

noncomputable section
namespace RootSubsetFields
open Polynomial

abbrev Roots (p : ℚ[X]) := ↥(p.rootSet p.SplittingField)

def action (p : ℚ[X]) :
    (p.SplittingField ≃ₐ[ℚ] p.SplittingField) →* Equiv.Perm (Roots p) :=
  MulAction.toPermHom _ _

def root (p : ℚ[X]) (i : Roots p) : p.SplittingField := i.val

theorem acts (p : ℚ[X]) (σ : p.SplittingField ≃ₐ[ℚ] p.SplittingField) (i : Roots p) :
    σ (root p i) = root p ((action p) σ i) := rfl

theorem distinct (p : ℚ[X]) : Function.Injective (root p) := Subtype.val_injective

/-- An automorphism of a splitting field is determined by its action on roots. -/
theorem action_injective (p : ℚ[X]) : Function.Injective (action p) := by
  intro σ τ h
  apply Polynomial.Gal.ext p (σ := σ) (τ := τ)
  intro x hx
  exact congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : Roots p))

abbrev rootField (p : ℚ[X]) (T : Finset (Roots p)) := subsetField ℚ (root p) T

/-- Fixed-field identity for an arbitrary separable polynomial over ℚ. -/
theorem fixed_field (p : ℚ[X]) (hsep : p.Separable) (T : Finset (Roots p)) :
    rootField p T = IntermediateField.fixedField (rootStabilizer (action p) T) := by
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField := IsGalois.of_separable_splitting_field hsep
  exact subsetField_eq_fixedField (action p) (acts p) (distinct p) T

/-- The primitive-element assertion works for all separable full-symmetric polynomials. -/
theorem primitive (p : ℚ[X]) (hsep : p.Separable)
    (hfull : Function.Surjective (action p)) (T : Finset (Roots p)) :
    rootField p T = IntermediateField.adjoin ℚ {∑ i ∈ T, root p i} := by
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField := IsGalois.of_separable_splitting_field hsep
  exact subsetField_eq_adjoin_sum (action p) (acts p) (distinct p) hfull T

/-- A specified embedding of the splitting field gives a bijection onto all roots
in its codomain. This keeps the same embedding in the analytic and algebraic models. -/
def rootsEquivVia (p : ℚ[X]) {L : Type*} [Field L] [Algebra ℚ L]
    (j : p.SplittingField →ₐ[ℚ] L) : Roots p ≃ ↥(p.rootSet L) :=
  Set.BijOn.equiv j ⟨rootSet_mapsTo j, j.injective.injOn,
    ((Polynomial.SplittingField.splits p).image_rootSet j).symm.le⟩

theorem rootsEquivVia_val (p : ℚ[X]) {L : Type*} [Field L] [Algebra ℚ L]
    (j : p.SplittingField →ₐ[ℚ] L) (x : Roots p) :
    (rootsEquivVia p j x).val = j (root p x) := rfl

end RootSubsetFields

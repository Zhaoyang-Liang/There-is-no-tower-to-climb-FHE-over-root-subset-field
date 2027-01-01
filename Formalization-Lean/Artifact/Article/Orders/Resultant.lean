import Artifact.Support.Combinatorics.Enumeration
import Artifact.Support.RootSubsetFields.Resultant
import Artifact.Article.Orders.AdjacentOrder
import Artifact.Article.Orders.OrderDiscriminant

/-! # The integral resultant and its norm for the trinomial family -/

noncomputable section
namespace RSF
open RootSubsetFields RSFBase Polynomial
open scoped Classical nonZeroDivisors

/-- The element ρ = Res(g,h) in the actual coefficient order. -/
abbrev trinomialResultant (m : ℕ) (T : Finset (Roots (trinomial m))) :
    coefficientRing (root (trinomial m)) T :=
  subsetResultant (root (trinomial m)) T (intTrinomial m)

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m) (T : Finset (Roots (trinomial m)))

include hm

theorem trinomialResultant_ne_zero : trinomialResultant m T ≠ 0 :=
  subsetResultant_ne_zero _ T (intTrinomial_all_roots hm) (distinct _)

theorem coe_trinomialResultant :
    ((trinomialResultant m T).val : (trinomial m).SplittingField) =
      crossProduct (root (trinomial m)) T :=
  coe_subsetResultant _ T (intTrinomial_all_roots hm)

include hev

/-- The signed rational field norm, written as the image of an integer. -/
theorem trinomialResultant_norm (hk : 1 ≤ T.card) :
    let b := (m - 2).choose (T.card - 1)
    Algebra.norm ℚ (trinomialResultant m T).val =
      algebraMap ℤ ℚ ((-1 : ℤ) ^ (m.choose 2 * b) * (intTrinomial m).discr ^ b) := by
  intro b
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  obtain ⟨t, ht⟩ := exists_fin_enumeration T
  let g : Fin m ≃ Roots p := (Finite.equivFinOfCardEq (root_count hm)).symm
  let j : p.SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply (algebraMap ℚ ℂ).injective
  rw [trinomialResultant, norm_subsetResultant _ T (intTrinomial_all_roots hm)
    (action p) (acts p) (distinct p) (trinomial_full_action hm hev) t ht g j hk,
    det_vandermonde_trinomial_sq hm g j, ← IsScalarTower.algebraMap_apply ℤ ℚ ℂ,
    map_mul, map_pow, map_neg, map_one, map_pow]

/-- The determinant of multiplication by ρ on the integral coefficient order
is the same signed integer as the field norm. -/
theorem trinomialResultant_norm_int (hk : 1 ≤ T.card) :
    let b := (m - 2).choose (T.card - 1)
    Algebra.norm ℤ (trinomialResultant m T) =
      (-1 : ℤ) ^ (m.choose 2 * b) * (intTrinomial m).discr ^ b := by
  let K := rootField (trinomial m) T
  let A := coefficientRing (root (trinomial m)) T
  let _ : IsFractionRing A K := coefficientRing_fraction _ _
  let _ : Module.Finite ℤ A := by
    refine coefficientRing_finite fun i _ => ⟨_, intTrinomial_monic hm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, intTrinomial_map]
    exact (Polynomial.mem_rootSet.mp i.property).2
  apply (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [← Algebra.norm_localization (Rₘ := ℚ) (Sₘ := K) ℤ ℤ⁰]
  exact trinomialResultant_norm hm hev T hk

/-- The absolute norm is exactly the absolute discriminant of the order. -/
theorem trinomialResultant_natAbs_norm_eq_discr (hk : 1 ≤ T.card)
    {I : Type*} [Fintype I] [DecidableEq I]
    (B : Module.Basis I ℤ (coefficientRing (root (trinomial m)) T)) :
    (Algebra.norm ℤ (trinomialResultant m T)).natAbs = (Algebra.discr ℤ B).natAbs := by
  rw [trinomialResultant_norm_int hm hev T hk, coefficientRing_discr hm hev T hk B]
  simp [Int.natAbs_mul, Int.natAbs_pow]

end RSF

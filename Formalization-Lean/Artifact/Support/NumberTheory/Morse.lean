import Artifact.Support.NumberTheory.Inertia
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# A full symmetric action criterion for monic integer polynomials

The field and the ring of integers have the same labelled roots. We use the
natural Galois action on integral roots to apply Mathlib's Morse criterion
and then transport the result to the field.
-/

noncomputable section
namespace RSFBase

open Polynomial
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℤ[X]} {q : ℚ[X]}

/-- A monic integer polynomial splitting in a number field already splits over its integers. -/
theorem splits_integers (hp : p.Monic) (hs : (p.map (algebraMap ℤ K)).Splits) :
    (p.map (algebraMap ℤ (𝓞 K))).Splits := by
  apply Splits.of_splits_map_of_injective (IsFractionRing.injective (𝓞 K) K)
  · rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) K]
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) K]
  intro x hx
  have hx' := (mem_roots (hp.map (algebraMap ℤ K)).ne_zero).mp hx
  rw [IsRoot.def, eval_map_algebraMap] at hx'
  exact ⟨⟨x, show IsIntegral ℤ x from ⟨p, hp, hx'⟩⟩, rfl⟩

/-- Passing to the ring of integers does not change the roots of a monic integer polynomial. -/
def integralRootEquiv (K : Type*) [Field K] [NumberField K] (hp : p.Monic)
    (hq : p.map (algebraMap ℤ ℚ) = q) : ↥(p.rootSet (𝓞 K)) ≃ ↥(q.rootSet K) := by
  subst q
  let j := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  have hj : Function.Injective j := IsFractionRing.injective (𝓞 K) K
  have hx (x : 𝓞 K) :
      x ∈ p.rootSet (𝓞 K) ↔ j x ∈ (p.map (algebraMap ℤ ℚ)).rootSet K := by
    rw [mem_rootSet_of_ne hp.ne_zero, mem_rootSet_of_ne (hp.map _).ne_zero,
      aeval_map_algebraMap, aeval_algHom_apply, map_eq_zero_iff _ hj]
  apply Set.BijOn.equiv j
  refine ⟨fun x h => (hx x).mp h, hj.injOn, ?_⟩
  intro y hy
  have hy' := (mem_rootSet.mp hy).2
  rw [aeval_map_algebraMap] at hy'
  let z : 𝓞 K := ⟨y, show IsIntegral ℤ y from ⟨p, hp, hy'⟩⟩
  exact ⟨z, (hx z).mpr hy, rfl⟩

theorem integralRootEquiv_apply (hp : p.Monic) (hq : p.map (algebraMap ℤ ℚ) = q)
    (x : p.rootSet (𝓞 K)) :
    (integralRootEquiv K hp hq x).val = (x.val : K) := by
  subst q
  rfl

/-- A monic polynomial irreducible over ℚ with at most one root collision at each
finite prime of its splitting field has the full symmetric Galois action. -/
theorem full_action_of_morse [IsGalois ℚ K] (hp : p.Monic)
    (hq : p.map (algebraMap ℤ ℚ) = q) (hirr : Irreducible q)
    (hs : (q.map (algebraMap ℚ K)).Splits)
    (hmorse : (p.map (algebraMap ℤ (𝓞 K))).Splits → ∀ m : MaximalSpectrum (𝓞 K),
      (p.rootSet (𝓞 K)).ncard ≤ (p.rootSet (𝓞 K ⧸ m.asIdeal)).ncard + 1) :
    Function.Surjective (MulAction.toPermHom Gal(K/ℚ) (q.rootSet K)) := by
  have hs' : (p.map (algebraMap ℤ K)).Splits := by
    rwa [← hq, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ K] at hs
  have hsO := splits_integers hp hs'
  let e := integralRootEquiv K hp hq
  have equivariant (σ : Gal(K/ℚ)) (x : p.rootSet (𝓞 K)) : e (σ • x) = σ • e x := by
    apply Subtype.ext
    simp only [e, integralRootEquiv_apply, Polynomial.rootSet.coe_smul]
    rfl
  have ht : MulAction.IsPretransitive Gal(K/ℚ) (p.rootSet (𝓞 K)) := by
    constructor
    intro x y
    have hx := minpoly.eq_of_irreducible hirr (mem_rootSet.mp (e x).property).2
    have hy := minpoly.eq_of_irreducible hirr (mem_rootSet.mp (e y).property).2
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit K).mp (hy.symm.trans hx)
    exact ⟨σ, e.injective ((equivariant σ x).trans (Subtype.ext hσ))⟩
  have hfull := hsO.surjective_toPermHom_of_iSup_inertia_eq_top (hmorse hsO)
    (iSup_inertia_eq_top K)
  intro τ
  obtain ⟨σ, hσ⟩ := hfull (e.symm.permCongr τ)
  refine ⟨σ, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy : σ • y = e.symm (τ (e y)) := DFunLike.congr_fun hσ y
  exact congrArg Subtype.val ((equivariant σ y).symm.trans (by rw [hy, e.apply_symm_apply]))

end RSFBase

import Artifact.Support.RootSubsetFields.Integrality
import Mathlib.Algebra.Polynomial.Lifts

/-! # Factoring an integral polynomial over the coefficient ring of a subset -/

namespace RootSubsetFields
open Polynomial

/-- The polynomial with all the roots is the original polynomial in the splitting field. -/
theorem subsetPoly_all_roots {p : ℚ[X]} (hp : p.Monic) (hsep : p.Separable) :
    subsetPoly (root p) Finset.univ = p.map (algebraMap ℚ p.SplittingField) := by
  classical
  have h : ∀ x, x ∈ (p.aroots p.SplittingField).toFinset ↔ x ∈ p.rootSet p.SplittingField :=
    fun x => by rw [rootSet_def]; rfl
  unfold subsetPoly root
  rw [← Finset.prod_subtype _ h (fun x => X - C x), Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val, aroots_def, Multiset.dedup_eq_self.mpr (nodup_roots hsep.map)]
  exact ((Polynomial.SplittingField.splits p).eq_prod_roots_of_monic (hp.map _)).symm

variable {ι E : Type*} [Field E] (α : ι → E) (T : Finset ι)

theorem subsetPoly_monic : (subsetPoly α T).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

variable [CharZero E]

/-- Lift the subset polynomial to its own integral coefficient ring. -/
theorem exists_subsetPoly_lift :
    ∃ g : (coefficientRing α T)[X], g.map (algebraMap (coefficientRing α T) E) = subsetPoly α T ∧
      g.natDegree = T.card ∧ g.Monic := by
  have h : subsetPoly α T ∈ lifts (algebraMap (coefficientRing α T) E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨coeffIn ℚ α T n, Algebra.subset_adjoin (Set.mem_range_self n)⟩, rfl⟩
  simpa only [natDegree_subsetPoly] using
    lifts_and_natDegree_eq_and_monic h (subsetPoly_monic α T)

variable [Fintype ι] [DecidableEq ι]

/-- Monic division over the coefficient ring yields the complementary factor,
with both degrees unchanged after extension to the common field. -/
theorem exists_subsetPoly_factors {f : ℤ[X]}
    (hf : f.map (algebraMap ℤ E) = subsetPoly α Finset.univ) :
    let R := coefficientRing α T
    ∃ g h : R[X], g.map (algebraMap R E) = subsetPoly α T ∧
      h.map (algebraMap R E) = subsetPoly α Tᶜ ∧
      g.Monic ∧ h.Monic ∧ g.natDegree = T.card ∧ h.natDegree = Nat.card ι - T.card ∧
      h = f.map (algebraMap ℤ R) /ₘ g ∧ g * h = f.map (algebraMap ℤ R) := by
  intro R
  obtain ⟨g, hg, hd, hm⟩ := exists_subsetPoly_lift α T
  let ρ := algebraMap R E
  let F := f.map (algebraMap ℤ R)
  let h := F /ₘ g
  have hi : Function.Injective ρ := by
    intro x y e
    exact Subtype.ext (Subtype.ext e)
  have hF : F.map ρ = subsetPoly α T * subsetPoly α Tᶜ := by
    rw [show F.map ρ = f.map (algebraMap ℤ E) from
      (Polynomial.map_map _ _ _).trans
        (by rw [← IsScalarTower.algebraMap_eq ℤ R E]), hf]
    exact (Finset.prod_mul_prod_compl T (fun i => X - C (α i))).symm
  have he : h.map ρ = subsetPoly α Tᶜ := by
    rw [show h = F /ₘ g from rfl, map_divByMonic _ hm, hF, hg,
      mul_divByMonic_cancel_left _ (subsetPoly_monic α T)]
  refine ⟨g, h, hg, he, hm, monic_of_injective hi (he.symm ▸ subsetPoly_monic α Tᶜ),
    hd, ?_, rfl, ?_⟩
  · rw [← natDegree_map_eq_of_injective hi, he, natDegree_subsetPoly, Finset.card_compl,
      Nat.card_eq_fintype_card]
  · apply Polynomial.map_injective ρ hi
    rw [Polynomial.map_mul, hg, he, hF]

end RootSubsetFields

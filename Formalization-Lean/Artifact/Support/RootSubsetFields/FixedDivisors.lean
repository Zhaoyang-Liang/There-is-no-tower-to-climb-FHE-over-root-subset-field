import Artifact.Support.RootSubsetFields.FiberCount
import Artifact.Support.Polynomial.DivisorCount
import Mathlib.FieldTheory.Finite.Basic

/-! # Descending labelled subset divisors to fixed fields -/

namespace RootSubsetFields
open Polynomial RSFBase

variable {ι L : Type*} [Fintype ι] [Field L] {α : ι → L} {k p s : ℕ}

/-- A fixed field for a positive power of Frobenius has at most p^s elements,
even when the ambient field is not algebraically closed. -/
theorem finite_frobenius_fixed_field (L : Type*) [Field L] [ExpChar L p]
    (hq : 1 < p ^ s) :
    let F := (iterateFrobenius L p s).eqLocusField (RingHom.id L)
    Finite F ∧ Nat.card F ≤ p ^ s := by
  classical
  intro F
  let P : L[X] := X ^ (p ^ s) - X
  let r := P.roots.toFinset
  have hr : r.card ≤ p ^ s :=
    P.roots.toFinset_card_le.trans
      (P.card_roots'.trans_eq (FiniteField.X_pow_card_sub_X_natDegree_eq L hq))
  have hm (x : F) : x.val ∈ r := by
    have hx : x.val ^ (p ^ s) = x.val := x.property
    rw [show r = _ from rfl, Multiset.mem_toFinset,
      Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero L hq)]
    simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, hx, sub_self]
  let f : F → r := fun x => ⟨x.val, hm x⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : ↥r => z.val) h)
  refine ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans ?_⟩
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A unique multiple root lies in the fixed field of every endomorphism
fixing the whole polynomial. The witness is immaterial in the separable case. -/
theorem exists_fixed_multiple_root (f : L[X]) (σ : L →+* L) (hσ : f.map σ = f) :
    ∃ a : σ.eqLocusField (RingHom.id L),
      ∀ x : L, rootMultiplicity x f = 2 → (∀ y, 2 ≤ rootMultiplicity y f → y = x) →
        x = a.val := by
  by_cases h : ∃ x : L, rootMultiplicity x f = 2 ∧ ∀ y, 2 ≤ rootMultiplicity y f → y = x
  · obtain ⟨x, hx, hu⟩ := h
    have hm := eq_rootMultiplicity_map (p := f) σ.injective x
    rw [hσ, hx] at hm
    exact ⟨⟨x, hu _ hm.le⟩, fun y hy _ => hu _ hy.ge⟩
  · exact ⟨0, fun x hx hu => (h ⟨x, hx, hu⟩).elim⟩

/-- Descend all selected subset polynomials to monic divisors over F.
The cardinality of a fiber is at most two, and the second label is possible
only for a divisor containing the designated linear factor. -/
theorem exists_subsetPoly_divisor_map
    (hα : Nat.card ι ≤ (Set.range α).ncard + 1)
    (F : Subfield L) (f : F[X]) (hf : f.map F.subtype = subsetPoly α Finset.univ)
    (a : F) (ha : ∀ x : L, rootMultiplicity x (subsetPoly α Finset.univ) = 2 →
      (∀ y, 2 ≤ rootMultiplicity y (subsetPoly α Finset.univ) → y = x) → x = a.val)
    (S : Set (Set.powersetCard ι k)) (hS : ∀ T ∈ S, ∀ n, (subsetPoly α T.val).coeff n ∈ F) :
    ∃ g : S → F[X], (∀ T, (g T).map F.subtype = subsetPoly α T.val.val) ∧
      (∀ T, g T ∈ monicDivisorsOfDegree f k) ∧
      (∀ y : F[X], {T | g T = y}.ncard ≤ 2) ∧
      (∀ y : F[X], ¬ X - C a ∣ y → {T | g T = y}.ncard ≤ 1) := by
  have hLift (T : S) : subsetPoly α T.val.val ∈ lifts F.subtype := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hS T.val T.property n⟩, rfl⟩
  choose g hg hd hm using fun T : S =>
    lifts_and_natDegree_eq_and_monic (hLift T) (subsetPoly_monic α T.val.val)
  have hle (y : F[X]) : {T | g T = y}.ncard ≤
      {T : Set.powersetCard ι k | subsetPoly α T.val = y.map F.subtype}.ncard := by
    refine Set.ncard_le_ncard_of_injOn Subtype.val ?_ Set.injOn_subtype_val
    rintro T (rfl : g T = y)
    exact (hg T).symm
  refine ⟨g, hg, ?_, fun y => (hle y).trans (subsetPoly_fiber_ncard_le_two hα k _), ?_⟩
  · intro T
    refine ⟨⟨(hd T).trans ((natDegree_subsetPoly _ _).trans T.val.property), hm T⟩, ?_⟩
    rw [← map_dvd_map' F.subtype, hf, hg]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun i => X - C (α i)) (Finset.subset_univ _)
  · intro y hy
    by_contra! h
    obtain ⟨x, hx, hu, _, hdiv, _⟩ := subsetPoly_fiber_double_root hα (h.trans_le (hle y))
    rw [ha x hx hu] at hdiv
    apply hy
    rw [← map_dvd_map' F.subtype, Polynomial.map_sub, map_X, map_C]
    exact hdiv

end RootSubsetFields

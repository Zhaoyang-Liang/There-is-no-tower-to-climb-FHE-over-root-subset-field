import Artifact.Support.RootSubsetFields.Elementary
import Artifact.Support.RootSubsetFields.Rational
import Artifact.Article.Fields.Galois

/-! # Embeddings and field structure of the trinomial family -/

noncomputable section
namespace RSF
open Polynomial RootSubsetFields

variable {m : ℕ} (hm : 2 ≤ m)
    (hev : Even m)

include hm in
theorem root_count : Nat.card (Roots (trinomial m)) = m := by
  rw [Nat.card_eq_fintype_card]
  exact (Polynomial.card_rootSet_eq_natDegree (trinomial_irreducible hm).separable
    (Polynomial.SplittingField.splits _)).trans (trinomial_degree hm)

include hm hev in
/-- Embeddings under the full symmetric action. An embedding of the splitting
field into ℂ specifies how to view all root-subset fields inside ℂ. -/
theorem embeddings (T : Finset (Roots (trinomial m)))
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    rootField p T = IntermediateField.fixedField (rootStabilizer (action p) T) ∧
    Module.finrank ℚ (rootField p T) = m.choose T.card ∧
    ∃ e : Set.powersetCard (Roots p) T.card ≃ (rootField p T →ₐ[ℚ] ℂ),
      ∀ U, (∀ n, e U (subsetESymmIn ℚ (root p) T n) = j (subsetESymm (root p) U.val n)) ∧
        (e U).fieldRange = (rootField p U.val).map j := by
  intro p
  have hfull := trinomial_full_action hm hev
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  obtain ⟨e, he⟩ := embeddings_by_subset (action p) (acts p) (distinct p) hfull T j
  refine ⟨fixed_field p (trinomial_irreducible hm).separable T, ?_, e, fun U =>
    ⟨map_subsetESymmIn (root p) T U.property (e U) j (he U).1, (he U).2⟩⟩
  exact (subsetField_degree (action p) (acts p) (distinct p) hfull T).trans
    (congrArg (fun n => Nat.choose n T.card) (root_count hm))

include hm hev in
/-- The five field-structure conclusions under the full symmetric action. -/
theorem fieldStructure (T : Finset (Roots (trinomial m))) (hpos : 0 < T.card)
    (hsmall : 2 * T.card < m) :
    let p := trinomial m
    IsAtom (rootField p T) ∧
    (¬ IsGalois ℚ (rootField p T)) ∧
    (∀ (S : Set ℕ) (L : Type*) [Field L] [CharZero L] [IsCyclotomicExtension S ℚ L],
      IsEmpty (rootField p T →ₐ[ℚ] L)) ∧
    Subsingleton (rootField p T ≃ₐ[ℚ] rootField p T) ∧
    Subsingleton (coefficientRing (root p) T ≃ₐ[ℤ] coefficientRing (root p) T) := by
  intro p
  have hfull := trinomial_full_action hm hev
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  have hs : 2 * T.card < Nat.card (Roots p) := by rw [root_count hm]; exact hsmall
  exact ⟨subsetField_isAtom (action p) (acts p) (distinct p) hfull T hpos hs,
    not_galois (action p) (acts p) (distinct p) hfull T hpos hs,
    fun S L _ _ _ => no_cyclotomic_embedding (action p) (acts p) (distinct p) hfull T hpos hs S L,
    aut_subsingleton (action p) (acts p) (distinct p) hfull T hs,
    coefficientRing_aut_subsingleton (action p) (acts p) (distinct p) hfull T hs⟩

/-- The general statement for a polynomial whose Galois action is full symmetric. -/
theorem primitiveElement (p : ℚ[X]) (hsep : p.Separable)
    (h : Function.Surjective (action p)) (T : Finset (Roots p)) :
    (∀ U : Finset (Roots p), U.card = T.card →
      subsetESymm (root p) U 1 = subsetESymm (root p) T 1 → U = T) ∧
    rootField p T = IntermediateField.adjoin ℚ {subsetESymm (root p) T 1} := by
  simp only [subsetESymm_one]
  exact ⟨fun _ hc he => subset_eq_of_sum_eq (action p) (acts p) (distinct p) h hc he,
    primitive p hsep h T⟩

include hm hev in
theorem trinomial_primitive (T : Finset (Roots (trinomial m))) :
    rootField (trinomial m) T =
      IntermediateField.adjoin ℚ {∑ i ∈ T, root (trinomial m) i} :=
  primitive _ (trinomial_irreducible hm).separable (trinomial_full_action hm hev) T

include hm hev in
/-- Non-membership of each individual selected root when the subset has at least two elements. -/
theorem individual_root_not_mem (T : Finset (Roots (trinomial m))) (ht : 1 < T.card)
    (i : Roots (trinomial m)) (hi : i ∈ T) :
    root (trinomial m) i ∉ rootField (trinomial m) T :=
  selected_root_not_mem _ (acts _) (distinct _) (trinomial_full_action hm hev) T ht i hi

end RSF

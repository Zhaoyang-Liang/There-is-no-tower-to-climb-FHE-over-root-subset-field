import Artifact.Support.LinearAlgebra.SymmetricExpansion
import Artifact.Support.RootSubsetFields.IntegralBases
import Artifact.Article.Fields.Galois
import Artifact.Article.Fields.Fields

/-! # Integral coordinates of the trinomial root subset field -/

noncomputable section
namespace RSF

open Polynomial RootSubsetFields RSFBase

/-- The two integral bases of Lemma 6, for any enumeration of the root subset. -/
theorem integralCoordinates {k m : ℕ} (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (T : Finset (Roots (trinomial m))) (t : Fin k ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T) :
    ∃ b s : Module.Basis (RectTuple k m) ℤ (coefficientRing (root (trinomial m)) T),
      (∀ a, ((b a).val : (trinomial m).SplittingField) =
        monomialSymmValue (fun i => (a i).val) (root (trinomial m) ∘ t)) ∧
      (∀ a, ((s a).val : (trinomial m).SplittingField) =
        schurValue a (root (trinomial m) ∘ t)) := by
  let p := trinomial m
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  refine integralBases h _ (intTrinomial_monic hm) (intTrinomial_degree hm)
    (root p) (distinct p) ?_ T t ht ?_
  · intro i
    rw [← Polynomial.aeval_map_algebraMap ℚ, intTrinomial_map]
    exact (Polynomial.mem_rootSet.mp i.property).2
  · have hd := subsetField_degree (action p) (acts p) (distinct p)
      (trinomial_full_action hm hev) T
    have hc : T.card = k := by
      rw [← ht, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [show Nat.card (Roots p) = m from root_count hm, hc] at hd
    exact hd

/-- Every element of the coefficient ring has a unique symmetric integer
polynomial representative of degree at most m-k in each variable. -/
theorem uniqueSymmetricRepresentative {k m : ℕ} (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (T : Finset (Roots (trinomial m))) (t : Fin k ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T) (y : coefficientRing (root (trinomial m)) T) :
    ∃! q : MvPolynomial (Fin k) ℤ, q.IsSymmetric ∧
      (∀ i, MvPolynomial.degreeOf i q ≤ m - k) ∧
      MvPolynomial.aeval (root (trinomial m) ∘ t) q = (y.val : (trinomial m).SplittingField) := by
  obtain ⟨b, _, hb, _⟩ := integralCoordinates hm hev h T t ht
  let α := root (trinomial m)
  let iK := (subsetField ℚ α T).val.toRingHom.toIntAlgHom
  let f := (iK.comp (coefficientRing α T).val).toLinearMap
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  exact existsUnique_symmetric_of_basis h f hf b hb y

end RSF

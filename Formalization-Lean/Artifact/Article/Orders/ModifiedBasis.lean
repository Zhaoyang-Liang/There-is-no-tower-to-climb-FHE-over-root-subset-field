import Artifact.Support.Combinatorics.Enumeration
import Artifact.Support.Polynomial.RemainderBasis
import Artifact.Support.RootSubsetFields.Factors
import Artifact.Article.Bases.IntegralCoordinates

/-! # The unscaled remainder-minor basis for the coefficient order -/

namespace RSF

open RSFBase RootSubsetFields Polynomial Module Set

/-- The determinants B_J form an integral basis of the coefficient order.
This step holds for every integer translation, independently of the later
congruence conditions needed to divide selected determinants. -/
theorem modifiedBasis {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (r : ℤ)
    (g : (coefficientRing (root (trinomial m)) T)[X])
    (hg : g.map (algebraMap (coefficientRing (root (trinomial m)) T)
      (trinomial m).SplittingField) = subsetPoly (root (trinomial m)) T) :
    let R := coefficientRing (root (trinomial m)) T
    let F := ((intTrinomial m).comp (X + C r)).map (algebraMap ℤ R)
    let G := g.comp (X + C (r : R))
    ∃ b : Basis (powersetCard (Fin m) T.card) ℤ R, ∀ J, b J = remainderMinor F G J := by
  classical
  intro R F G
  let p := trinomial m
  obtain ⟨t, ht⟩ := exists_fin_enumeration T
  have h : T.card ≤ m := (Finset.card_le_univ T).trans_eq
    (Nat.card_eq_fintype_card.symm.trans (root_count hm))
  obtain ⟨_, s, _, hs⟩ := integralCoordinates hm hev h T t ht
  let f := algebraMap R p.SplittingField
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext e)
  have hg' : g.Monic := monic_of_injective hf (hg.symm ▸ subsetPoly_monic _ _)
  have hdeg : g.natDegree = T.card := by
    rw [← natDegree_map_eq_of_injective hf, hg, natDegree_subsetPoly]
  refine remainderMinor_basis h f hf ((distinct p).comp t.injective) s hs
    ((intTrinomial m).comp (X + C r)) ((intTrinomial_monic hm).comp_X_add_C _)
    ?_ G (hg'.comp_X_add_C _) ?_ r ?_
  · rw [natDegree_comp, natDegree_X_add_C, mul_one, intTrinomial_degree hm]
  · unfold G
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
  · intro i
    unfold G
    rw [eval₂_comp, eval₂_add, eval₂_X, eval₂_C, map_intCast, sub_add_cancel,
      ← eval_map, hg]
    apply (eval_subsetPoly_eq_zero_iff (distinct p) T (t i)).mpr
    have hi := Finset.mem_map_of_mem t (Finset.mem_univ i)
    rwa [ht] at hi

end RSF

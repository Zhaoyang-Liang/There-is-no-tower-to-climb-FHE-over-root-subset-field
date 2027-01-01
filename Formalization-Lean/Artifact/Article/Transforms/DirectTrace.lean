import Artifact.Support.RootSubsetFields.IntegralTraceMoments
import Artifact.Article.Transforms.NeighborTrace
import Artifact.Article.Arithmetic.TracePowerSums
import Artifact.Article.Bases.IntegralCoordinates

/-! # U06. Direct evaluation of trace moments -/

namespace RSF
open Polynomial RootSubsetFields RSFBase
open scoped Classical

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- For any number of inputs, use only integer polynomials and the power-sum
table to compute a trace moment. The reduced output is the alternant of its
Schur coordinates. Reading sorted coefficients recovers the integers and
gives the same coordinates after reduction modulo any positive integer. -/
theorem directTrace {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 0 < T.card) (hlt : T.card < m)
    (t : Fin T.card ↪ Roots (trinomial m)) (ht : Finset.univ.map t = T)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let α := root (trinomial m)
    let R := coefficientRing α T
    let f := intTrinomial m
    ∃ (g h : R[X]) (hmg : g.Monic) (hmh : h.Monic)
      (φ : R →+* TwoRoot.Quotient g h)
      (S : Module.Basis (Set.powersetCard (Fin m) T.card) ℤ R)
      (P : R → MvPolynomial (Fin T.card) ℤ),
      g.map (algebraMap R (trinomial m).SplittingField) = subsetPoly α T ∧
      g.natDegree = T.card ∧ h.natDegree = m - T.card ∧
      h = f.map (algebraMap ℤ R) /ₘ g ∧ g.map φ = TwoRoot.replacement g h ∧
      (∀ J, ((S J).val : (trinomial m).SplittingField) =
        schurValue ((tupleSubsetEquiv hlt.le).symm J) (α ∘ t)) ∧
      (∀ z, (P z).IsSymmetric ∧ (∀ i, (P z).degreeOf i ≤ m - T.card) ∧
        MvPolynomial.aeval (α ∘ t) (P z) = (z.val : (trinomial m).SplittingField)) ∧
      ∀ (n : ℕ) (W : Fin n → TwoRoot.Quotient g h) (c : Fin n → R)
        (a b : ℕ), b < m - T.card →
        let A := gridReduce f (TwoRoot.momentPolynomial hmg hmh P W c f m (tracePowerSum m) a b)
        let z := TwoRoot.mixedTrace φ W c a b
        A = alternantCombination hlt.le (fun J => S.repr z J) ∧
        ∀ J, A.coeff (alternantExponent J 1) = S.repr z J ∧
          ∀ N : ℕ, (MvPolynomial.map (Int.castRingHom (ZMod N)) A).coeff
            (alternantExponent J 1) = (S.repr z J : ZMod N) := by
  intro α R f
  obtain ⟨g, h, hg, _, hmg, hmh, hdg, hdh, hq, hp, e, he, φ, hφ, _, _⟩ :=
    rootSubstitution_trace hm hev T hk hlt j
  rw [root_count hm] at hdh
  obtain ⟨_, s, _, hs⟩ := integralCoordinates hm hev hlt.le T t ht
  let S := s.reindex (tupleSubsetEquiv hlt.le)
  have hs' (J) : ((S J).val : (trinomial m).SplittingField) =
      schurValue ((tupleSubsetEquiv hlt.le).symm J) (α ∘ t) := by
    rw [show S = _ from rfl, Module.Basis.reindex_apply, hs]
  have hS (J) : MvPolynomial.aeval (α ∘ t)
      (schurPolynomial ((tupleSubsetEquiv hlt.le).symm J)) =
        ((S J).val : (trinomial m).SplittingField) := by
    rw [hs']
    exact aeval_schurPolynomial ((distinct _).comp t.injective) _
  choose P hP using fun z => (uniqueSymmetricRepresentative hm hev hlt.le T t ht z).exists
  refine ⟨g, h, hmg, hmh, φ, S, P, hg, hdg, hdh, hq, hφ, hs', hP, ?_⟩
  intro n W c a b hb A z
  have hx : subsetPoly (α ∘ t) Finset.univ = subsetPoly α T := by
    refine Eq.trans ?_ (congrArg (subsetPoly α) ht)
    simp only [subsetPoly, Finset.prod_map, Function.comp_apply]
  have hA : A = alternantCombination hlt.le (fun J => S.repr z J) :=
    gridReduce_momentPolynomial (distinct _) hx (intTrinomial_monic hm)
      (intTrinomial_degree hm) (by omega) (intTrinomial_all_roots hm) hg hmg hmh hp φ hφ j
      (tracePowerSum_add hm hk hb j) e he P (fun z => ⟨(hP z).1, (hP z).2.2⟩)
      W c a ((Nat.card_eq_fintype_card).symm.trans (root_count hm)) hlt.le S hS
  exact ⟨hA, sorted_coeff_of_eq_alternant hA⟩

end RSF

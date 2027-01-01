import Artifact.Support.RootSubsetFields.OrderedTraceMoments
import Artifact.Support.RootSubsetFields.AlternantReduction

/-! # Integral coefficient recovery for direct trace moments -/

namespace RootSubsetFields
open RSFBase Matrix

variable {ι E L γ : Type*} [Fintype ι] [DecidableEq ι] [Field E] [CharZero E]
  [Field L] [CharZero L] [Fintype γ] {k m b : ℕ} {f : Polynomial ℤ} {η : ℕ → ℤ}

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- After reduction in every variable, the direct moment polynomial is
exactly the integral alternant of the trace coordinates. -/
theorem gridReduce_momentPolynomial {α : ι → E} (hinj : Function.Injective α)
    {T : Finset ι} {x : Fin k → E} (hx : subsetPoly x Finset.univ = subsetPoly α T)
    (hf : f.Monic) (hd : f.natDegree = m) (hm : 0 < m)
    (hα : f.map (algebraMap ℤ E) = subsetPoly α Finset.univ)
    {g h : Polynomial (coefficientRing α T)}
    (hg : g.map (algebraMap (coefficientRing α T) E) = subsetPoly α T)
    (hmg : g.Monic) (hmh : h.Monic) (hp : g * h = f.map (algebraMap ℤ (coefficientRing α T)))
    (φ : coefficientRing α T →+* TwoRoot.Quotient g h)
    (hφ : g.map φ = TwoRoot.replacement g h)
    (j : E →ₐ[ℚ] L)
    (hη : ∀ q : Fin m, (η (q.val + b) : L) = ∑ i, j (α i) ^ (q.val + b))
    (e : Set.powersetCard ι k → (subsetField ℚ α T →ₐ[ℚ] L))
    (he : ∀ U n, e U (coeffIn ℚ α T n) = j ((subsetPoly α U.val).coeff n))
    (P : coefficientRing α T → MvPolynomial (Fin k) ℤ)
    (hP : ∀ z, (P z).IsSymmetric ∧ MvPolynomial.aeval x (P z) = (z.val : E))
    (W : γ → TwoRoot.Quotient g h) (c : γ → coefficientRing α T) (a : ℕ)
    (hc : Fintype.card ι = m) (hk : k ≤ m)
    (S : Module.Basis (Set.powersetCard (Fin m) k) ℤ (coefficientRing α T))
    (hS : ∀ J, MvPolynomial.aeval x (schurPolynomial ((tupleSubsetEquiv hk).symm J)) =
      ((S J).val : E)) :
    gridReduce f (TwoRoot.momentPolynomial hmg hmh P W c f m η a b) =
      alternantCombination hk (fun J => S.repr (TwoRoot.mixedTrace φ W c a b) J) := by
  have hβ (i : ι) : Polynomial.aeval ((j ∘ α) i) f = 0 := by
    rw [← Polynomial.eval_map_algebraMap, ← subsetPoly_all_comp_embedding α hα j,
      eval_subsetPoly_eq_zero_iff (α := j ∘ α) (j.injective.comp hinj)]
    exact Finset.mem_univ i
  refine gridReduce_eq_alternant_of_orderings (β := j ∘ α) hf hd hm
    (j.injective.comp hinj) hc hβ hk _ _ ?_ ?_
  · intro t ht
    exact DirectTrace.eval_polynomial_repeated _ _ hf hd hm hβ hη a t ht
  · intro U t
    exact (aeval_momentPolynomial_ordered hinj hx hf hd hm hα hg hmg hmh hp φ hφ
      j hη e he P hP W c a U t).trans
      (aeval_alternantCombination_of_basis hx j (subsetPoly_ordered_of_embedding t j)
        (e U) (he U) hk S hS (TwoRoot.mixedTrace φ W c a b)).symm

end RootSubsetFields

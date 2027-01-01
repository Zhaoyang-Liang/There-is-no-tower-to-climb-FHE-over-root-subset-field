import Artifact.Support.Polynomial.TwoRootMoments
import Artifact.Support.RootSubsetFields.SymmetricEvaluation

/-! # Direct evaluation agrees with relative trace on each ordered subset -/

namespace RootSubsetFields
open RSFBase Matrix

variable {ι E L γ : Type*} [Fintype ι] [DecidableEq ι] [Field E] [CharZero E]
  [Field L] [CharZero L] [Fintype γ] {k m b : ℕ} {f : Polynomial ℤ} {η : ℕ → ℤ}

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- An entry of the direct integer polynomial, on any ordering of a subset,
is its Vandermonde determinant times the corresponding embedded trace. -/
theorem aeval_momentPolynomial_ordered {α : ι → E} (hinj : Function.Injective α)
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
    (U : Set.powersetCard ι k) (t : Fin k ≃ ↑U.val) :
    MvPolynomial.aeval (fun i => j (α (t i)))
      (TwoRoot.momentPolynomial hmg hmh P W c f m η a b) =
      (vandermonde (fun i => j (α (t i)))).det * e U (TwoRoot.mixedTrace φ W c a b).val := by
  let σ := (e U).toRingHom.comp (algebraMap (coefficientRing α T) (subsetField ℚ α T))
  obtain ⟨w, hw, h₀, h₁, htr⟩ :=
    exists_neighbor_evaluations α T hinj hα g h hg hmg hmh hp j U.val (e U) (he U)
  have hβ (i : ι) : Polynomial.aeval ((j ∘ α) i) f = 0 := by
    rw [← Polynomial.eval_map_algebraMap, ← subsetPoly_all_comp_embedding α hα j,
      eval_subsetPoly_eq_zero_iff (α := j ∘ α) (j.injective.comp hinj)]
    exact Finset.mem_univ i
  refine TwoRoot.eval_momentPolynomial hmg hmh P φ W c a hf hd hm (j ∘ α) hβ hη
    U.val t σ w hw h₀ h₁ htr ?_ ?_
  · intro z
    exact aeval_symmetric_of_coeffIn hx j (subsetPoly_ordered_of_embedding t j)
      (e U) (he U) (hP z).1 (hP z).2
  · intro z r l
    let p : NeighborPair U := (t r, l)
    have hsub := eval_neighborSubstitution α T g h hg φ hφ j U.val (e U) (he U)
      (t r).property (Finset.mem_compl.mp l.property)
      (e (neighborSubset U p)) (he (neighborSubset U p)) (w p) (hw p) (h₀ p) (h₁ p) z
    exact (aeval_symmetric_of_coeffIn hx j (subsetPoly_update_of_embedding t j r l)
      (e (neighborSubset U p)) (he (neighborSubset U p)) (hP z).1 (hP z).2).trans hsub.symm

end RootSubsetFields

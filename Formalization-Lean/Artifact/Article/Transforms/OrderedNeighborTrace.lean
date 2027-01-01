import Artifact.Support.RootSubsetFields.NeighborTraceReindex
import Artifact.Support.HomomorphicEncryption.TraceEvaluation
import Artifact.Article.Transforms.NeighborTrace
import Artifact.Article.Transforms.NTWeights

/-! # One angular labeling and integral basis for NTWeights and NeighborTrace -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields RSFBase.HomomorphicEncryption
open Matrix Set Module Polynomial
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The same embeddings and power grid evaluate the monomial basis, the
rounded weight polynomial and the trace transform at all positive input scales.
In particular the equal-scale case does not require new witnesses. -/
theorem trinomial_ordered_neighborTrace {m k : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (hk : 0 < k) (hlt : k < m) (T : Finset (Roots (trinomial m)))
    (t : Fin k ↪ Roots (trinomial m)) (ht : Finset.univ.map t = T)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    let R := coefficientRing (root p) T
    let K := rootField p T
    letI : IsFractionRing R K := coefficientRing_fraction (root p) T
    ∃ (g : Fin m ≃ Roots p) (B : Basis (powersetCard (Fin m) k) ℤ R)
      (e : powersetCard (Fin m) k ≃ (K →ₐ[ℚ] ℂ)) (u q : R[X])
      (hu : u.Monic) (hq : q.Monic) (σ : R →+* TwoRoot.Quotient u q)
      (grid : ∀ U : powersetCard (Fin m) k, NeighborPair U → (TwoRoot.Quotient u q →+* ℂ)),
      let v := j ∘ root p ∘ g
      let M := monomialMatrix hlt.le v
      let ev := fun U => (e U).toRingHom
      let tr := Algebra.trace R (TwoRoot.Quotient u q)
      (∀ i, conj (v i) = v i.rev ∧ sectorCenter m (v i) = indexedCenter i) ∧
      (∀ J, ((B J).val : p.SplittingField) =
        monomialSymmValue (fun i => ((tupleSubsetEquiv hlt.le).symm J i).val) (root p ∘ t)) ∧
      (∀ (x : R) U, (M *ᵥ fun J => (B.repr x J : ℂ)) U = e U x.val) ∧
      u.map (algebraMap R p.SplittingField) = subsetPoly (root p) T ∧
      q.map (algebraMap R p.SplittingField) = subsetPoly (root p) Tᶜ ∧
      u.natDegree = k ∧ q.natDegree = m - k ∧
      q = (intTrinomial m).map (algebraMap ℤ R) /ₘ u ∧
      u * q = (intTrinomial m).map (algebraMap ℤ R) ∧
      u.map σ = TwoRoot.replacement u q ∧
      (∀ U l (x : R), grid U l (algebraMap R (TwoRoot.Quotient u q) x) = e U x.val) ∧
      (∀ U l, grid U l (TwoRoot.generator u q false) = v l.1) ∧
      (∀ U l, grid U l (TwoRoot.generator u q true) = v l.2) ∧
      (∀ U l x, grid U l (σ x) = e (neighborSubset U l) x.val) ∧
      TraceEvaluation ev neighborSubset grid σ tr ∧
      (∀ A : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℂ,
        ConjMatrix (subsetConjugation k Fin.revPerm) A →
        let C := neighborWeightCoeffs (Fintype.card_fin m) v A
        (∀ J, ((M⁻¹ *ᵥ fun U => A U U) J).im = 0) ∧
        (∀ a b J, ((M⁻¹ *ᵥ fun U => C U a b) J).im = 0) ∧
        ∀ Δw : ℝ, 0 < Δw → ∀ U (l : NeighborPair U),
          let W := ntWeights hlt.le v B Δw A u q
          e U W.1.val / Δw - A U U = ntEncodeResidual hlt.le v Δw (fun V => A V V) U ∧
          grid U l W.2 / Δw - A U (neighborSubset U l) = gridValue
            (Matrix.of fun a b => ntEncodeResidual hlt.le v Δw (fun V => C V a b) U)
            (v l.1) (v l.2)) ∧
      ∀ (ι : Type*) [Fintype ι] (Δ : ι → ℝ), (∀ i, 0 < Δ i) →
        TraceOutputFormula B σ tr (TwoRoot.basis hu hq) ev neighborSubset grid Δ := by
  intro p R K
  let _ : IsFractionRing R K := coefficientRing_fraction (root p) T
  have hT : T.card = k := by
    rw [← ht, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  obtain ⟨b, _, e, hb, _, hM, _, hd, _⟩ :=
    trinomial_evaluationByMinors hm hev hlt.le T t ht g j
  let B := b.reindex (tupleSubsetEquiv hlt.le)
  have htr := rootSubstitution_trace hm hev T (hT.symm ▸ hk) (hT.symm ▸ hlt) j
  obtain ⟨u, q, hu, hq, hmu, hmq, hdu, hdq, hdiv, hmul, σ, grid, hσ, hr, h₀, h₁, hs, ht'⟩ :=
    htr.reindex t ht g e hd
  refine ⟨g, B, e, u, q, hmu, hmq, σ, grid, ?_⟩
  intro v M ev tr
  let evR (U : powersetCard (Fin m) k) : R →+* ℂ :=
    (e U).toRingHom.comp R.val.toRingHom
  have he (x : R) (U) : (M *ᵥ fun J => (B.repr x J : ℂ)) U = evR U x := by
    unfold M
    rw [← hM]
    exact congrFun (mulVec_int_basis B evR x) U
  have htrace : TraceEvaluation ev neighborSubset grid σ tr := ht'
  refine ⟨hg, ?_, he, hu, hq, hdu, hdq, hdiv, hmul, hσ, hr, h₀, h₁, hs, htrace, ?_, ?_⟩
  · intro J
    rw [show B = b.reindex (tupleSubsetEquiv hlt.le) from rfl, Basis.reindex_apply, hb]
  · intro A hA C
    have hv : Function.Injective v := j.injective.comp ((distinct p).comp g.injective)
    obtain ⟨hD, hC⟩ := ntWeights_real hlt.le v A hv (fun i => (hg i).1) hA
    refine ⟨hD, hC, ?_⟩
    intro Δw hw U l
    exact ntWeights_eval hlt.le v B Δw A hv hw u q U l (evR U) (grid U l)
      (fun x => he x U) (hr U l) (h₀ U l) (h₁ U l)
  · intro ι _ Δ hΔ
    exact traceOutput_formula B σ tr (TwoRoot.basis hmu hmq) ev neighborSubset grid htrace Δ hΔ

end RSF

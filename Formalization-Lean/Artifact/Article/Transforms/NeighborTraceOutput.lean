import Artifact.Support.RootSubsetFields.NeighborOutput
import Artifact.Article.Transforms.NeighborTrace
import Artifact.Article.Bases.IntegralCoordinates

/-! # Exact output identities at equal and different input scales -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Set Module
open scoped Classical

variable {m k : ℕ} {ι : Type*} [Fintype ι]

/-- L39. The actual monomial symmetric basis and the substitution from
the trinomial realize the public trace transform at arbitrary positive scales. -/
theorem trinomial_neighborTrace_scales (hm : 2 ≤ m) (hev : Even m)
    (hk : 0 < k) (hlt : k < m) (T : Finset (Roots (trinomial m)))
    (t : Fin k ↪ Roots (trinomial m)) (ht : Finset.univ.map t = T)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) (Δ : ι → ℝ) (hΔ : ∀ i, 0 < Δ i) :
    let p := trinomial m
    ∃ b : Basis (powersetCard (Fin m) k) ℤ (coefficientRing (root p) T),
      (∀ J, ((b J).val : p.SplittingField) =
        monomialSymmValue (fun i => ((tupleSubsetEquiv hlt.le).symm J i).val) (root p ∘ t)) ∧
      NeighborTraceFormula (root p) T (intTrinomial m) j b Δ := by
  intro p
  have hT : T.card = k := by
    rw [← ht, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨B, _, hB, _⟩ := integralCoordinates hm hev hlt.le T t ht
  let b := B.reindex (tupleSubsetEquiv hlt.le)
  have htr := rootSubstitution_trace hm hev T (hT.symm ▸ hk) (hT.symm ▸ hlt) j
  refine ⟨b, ?_, htr.output_formula b Δ hΔ⟩
  intro J
  rw [show b = B.reindex (tupleSubsetEquiv hlt.le) from rfl, Basis.reindex_apply, hB]

/-- L12. The common-scale output formula is the constant-scale instance of L39. -/
theorem trinomial_neighborTrace_uniform (hm : 2 ≤ m) (hev : Even m)
    (hk : 0 < k) (hlt : k < m) (T : Finset (Roots (trinomial m)))
    (t : Fin k ↪ Roots (trinomial m)) (ht : Finset.univ.map t = T)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ)
    (ι : Type*) [Fintype ι] (Δ : ℝ) (hΔ : 0 < Δ) :
    let p := trinomial m
    ∃ b : Basis (powersetCard (Fin m) k) ℤ (coefficientRing (root p) T),
      (∀ J, ((b J).val : p.SplittingField) =
        monomialSymmValue (fun i => ((tupleSubsetEquiv hlt.le).symm J i).val) (root p ∘ t)) ∧
      NeighborTraceFormula (root p) T (intTrinomial m) j b (fun _ : ι => Δ) :=
  trinomial_neighborTrace_scales hm hev hk hlt T t ht j (fun _ : ι => Δ) (fun _ => hΔ)

end RSF

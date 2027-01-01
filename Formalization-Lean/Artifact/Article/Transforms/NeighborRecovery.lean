import Artifact.Support.LinearAlgebra.AdditiveCompoundSplit
import Artifact.Support.RootSubsetFields.NeighborMomentReindex
import Artifact.Article.Encoding.SlotConjugation
import Artifact.Article.Bases.IntegralEvaluation
import Artifact.Article.Transforms.NeighborTrace
import Artifact.Article.Fields.RootLabels

/-! # L16. Exact single-replacement recovery in the Schur integral basis -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Matrix Set Module
open scoped Classical

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- There is one family of additive maps for all integer blocks and all inputs.
The third compound uses precisely the indices in Fin 3 × Fin (m−3). -/
theorem trinomial_neighbor_recovery {m k : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (hk : 0 < k) (hlt : k < m) (T : Finset (Roots (trinomial m)))
    (t : Fin k ↪ Roots (trinomial m)) (ht : Finset.univ.map t = T)
    (g : Fin m ≃ Roots (trinomial m)) (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    let v := j ∘ root p ∘ g
    let R := coefficientRing (root p) T
    let X := mulXTrinomial m
    ∃ (b : Basis (powersetCard (Fin m) k) ℤ R)
      (d : powersetCard (Fin m) k ≃ (rootField p T →ₐ[ℚ] ℂ))
      (F : Fin k × Fin (m - k) → (R →+ R)),
      (∀ J, ((b J).val : p.SplittingField) =
        schurValue ((tupleSubsetEquiv hlt.le).symm J) (root p ∘ t)) ∧
      (Matrix.of fun U V => d U (b V).val) = schurMatrix hlt.le v ∧
      (∀ (s : R) (U V : powersetCard (Fin m) k) (i l : Fin m),
        i ∈ U.val → l ∉ U.val → V.val = insert l (U.val.erase i) →
        d V s.val = ∑ a, v i ^ a.1.val * v l ^ a.2.val * d U (F a s).val) ∧
      ∀ (C : Matrix (Fin m) (Fin m) ℤ) (z : Fin m → ℤ) (x y s : R),
        let M := X * C - C * X
        let Z := powerCombination X z
        additiveCompoundMap b (M + Z) (x + y * s) =
          additiveCompoundMap b (M + Z) x + additiveCompoundMap b Z y * s +
          ∑ a : Fin k × Fin (m - k), additiveCompoundMap b (X ^ a.1.val * M * X ^ a.2.val) y *
            F a s := by
  intro p v R X
  have hT : T.card = k := by
    rw [← ht, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨_, b₀, d, _, hb, _, hS, hd, _⟩ :=
    trinomial_evaluationByMinors hm hev hlt.le T t ht g j
  obtain ⟨e, he, F₀, hF₀⟩ := (rootSubstitution_trace hm hev T (hT.symm ▸ hk)
    (hT.symm ▸ hlt) j).exists_neighborMoments
  obtain ⟨F, hF⟩ := hF₀.reindex he t ht g d hd
  let b := b₀.reindex (tupleSubsetEquiv hlt.le)
  refine ⟨b, d, F, ?_, hS, hF, ?_⟩
  · intro J
    rw [show b = b₀.reindex (tupleSubsetEquiv hlt.le) from rfl, Basis.reindex_apply, hb]
  intro C z x y s
  let d' : powersetCard (Fin m) k → (R →+* ℂ) :=
    fun U => (d U).toRingHom.comp R.val.toRingHom
  have hinj : Function.Injective (fun r => fun U => d' U r) := by
    let U := powersetCard.map k g.symm.toEmbedding (⟨T, hT⟩ : powersetCard (Roots p) k)
    exact fun _ _ eq => Subtype.ext ((d U).injective (congrFun eq U))
  have hv : Function.Injective v := j.injective.comp ((distinct p).comp g.injective)
  have hr : ∀ i, v i ^ m - v i + 2 = 0 :=
    fun i => complexRoot_equation (rootsEquivVia p j (g i))
  have hslot : ∀ U V, schurMatrix hlt.le v U V = d' U (b V) :=
    fun U V => congrArg (fun A => A U V) hS.symm
  let δ := fun U : powersetCard (Fin m) k => (1 : ℂ) ^ k * (vandermonde (selectedValues v U)).det
  have hδ : ∀ U, δ U ≠ 0 := fun U =>
    mul_ne_zero (pow_ne_zero _ one_ne_zero) (selected_vandermonde_ne_zero hv U)
  exact additiveCompoundMap_recover_split b d' hinj hv hslot (rowFactors_mul_schur hlt.le 1 hv)
    hδ (vandermonde_mulXTrinomial hm hr) (fun a => F a s) s (hF s) C z x y

end RSF

import Artifact.Support.RootSubsetFields.Conjugation
import Artifact.Article.Fields.RootConjugation
import Artifact.Support.Combinatorics.Involution
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Conjugate embeddings and signature of trinomial root-subset fields -/

namespace RSF
open RootSubsetFields NumberField
open scoped ComplexConjugate

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m)))

include hm hev in
/-- Given the embedding indexing, conjugating a coordinate applies the corresponding
root permutation. This also transports the image fields. -/
theorem embeddingConjugation
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ)
    (e : Set.powersetCard (Roots (trinomial m)) T.card ≃ (rootField (trinomial m) T →ₐ[ℚ] ℂ))
    (he : ∀ U n, e U (subsetESymmIn ℚ (root (trinomial m)) T n) =
      j (subsetESymm (root (trinomial m)) U.val n)) :
    let p := trinomial m
    ∃ c : Equiv.Perm (Roots p), Function.Involutive c ∧ (∀ i, c i ≠ i) ∧
      (∀ i, conj (j (root p i)) = j (root p (c i))) ∧
      ∀ U, (starRingEnd ℂ).toRatAlgHom.comp (e U) = e (Set.powersetCard.map T.card c.toEmbedding U) ∧
        ((rootField p U.val).map j).map (starRingEnd ℂ).toRatAlgHom =
          (rootField p (U.val.map c.toEmbedding)).map j ∧
        (ComplexEmbedding.IsReal (e U).toRingHom ↔ U.val.map c.toEmbedding = U.val) := by
  obtain ⟨c, hinv, hfree, hc⟩ := rootConjugation hm hev j
  exact ⟨c, hinv, hfree, hc, fun U =>
    ⟨conj_embedding _ _ _ hc T e he U, map_conj_subsetField _ _ _ hc U.val,
      isReal_embedding_iff _ _ _ hc T e he U⟩⟩

include hm hev in
/-- Exact count of real embeddings. The count is zero precisely at odd levels. -/
theorem card_real_embeddings :
    Nat.card (rootField (trinomial m) T →ₐ[ℚ] ℝ) =
      if Even T.card then (m / 2).choose (T.card / 2) else 0 := by
  let j : (trinomial m).SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨_, _, e, he⟩ := embeddings hm hev T j
  obtain ⟨c, hinv, hfree, hc⟩ := rootConjugation hm hev j
  refine (card_real_embeddings_eq_fixed (root (trinomial m)) j c hc T e
    (fun U => (he U).1)).trans ?_
  rw [RSFBase.card_fixed_subsets c hinv hfree, root_count hm]

include hm hev in
theorem card_real_embeddings_of_odd (hodd : Odd T.card) :
    Nat.card (rootField (trinomial m) T →ₐ[ℚ] ℝ) = 0 := by
  simp only [card_real_embeddings hm hev, Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]

include hm hev in
theorem totallyComplex_of_odd (hodd : Odd T.card) :
    NumberField.IsTotallyComplex (rootField (trinomial m) T) := by
  have h0 := card_real_embeddings_of_odd hm hev T hodd
  rw [Nat.card_eq_zero] at h0
  have h : IsEmpty (rootField (trinomial m) T →ₐ[ℚ] ℝ) :=
    h0.resolve_right (not_infinite_iff_finite.mpr inferInstance)
  constructor
  intro v
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  exact fun hv => h.false (InfinitePlace.embedding_of_isReal hv).toRatAlgHom

include hm hev in
/-- At an odd level each pair of embeddings is represented by the two Boolean choices. -/
theorem odd_embedding_pairs (hodd : Odd T.card) (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    ∃ f : Fin (m.choose T.card / 2) × Bool ≃ (rootField (trinomial m) T →ₐ[ℚ] ℂ),
      ∀ i, (starRingEnd ℂ).toRatAlgHom.comp (f (i, false)) = f (i, true) := by
  obtain ⟨_, _, e, he⟩ := embeddings hm hev T j
  obtain ⟨c, hinv, hfree, hc⟩ := rootConjugation hm hev j
  have hj := RSFBase.odd_subset_pairs c hinv hfree hodd
  rw [root_count hm] at hj
  obtain ⟨b, hb⟩ := hj
  refine ⟨b.trans e, fun i => ?_⟩
  exact (conj_embedding _ _ _ hc T e (fun U => (he U).1) (b (i, false))).trans
    (congrArg e (Subtype.ext (hb i).symm))

end RSF

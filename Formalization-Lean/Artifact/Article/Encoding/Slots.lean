import Artifact.Article.Fields.Signature
import Artifact.Support.NumberTheory.Representatives
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.PiLex

/-! # Real scalar extension in the lexicographically chosen slot coordinates -/

noncomputable section
namespace RSF

open RootSubsetFields
open scoped TensorProduct ComplexConjugate

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Labels

variable {ι : Type*} {m k : ℕ} (g : Fin m ≃ ι)

/-- Ascending tuple of labels, equipped with lexicographic order. -/
def sortedIndices (U : Set.powersetCard ι k) : Lex (Fin k → Fin m) :=
  toLex (fun i => Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.map k g.symm.toEmbedding U) i)

theorem sortedIndices_injective : Function.Injective (sortedIndices (k := k) g) := by
  intro U V h
  apply Subtype.ext
  apply Finset.map_injective g.symm.toEmbedding
  change (Set.powersetCard.map k g.symm.toEmbedding U).val =
    (Set.powersetCard.map k g.symm.toEmbedding V).val
  congr 1
  apply Set.powersetCard.ofFinEmbEquiv.symm.injective
  ext i : 1
  exact congrFun (toLex.injective h) i

/-- Take the first tuple of each orbit, including singletons at even levels. -/
def slotReps (c : Equiv.Perm ι) (k : ℕ) : Set (Set.powersetCard ι k) :=
  {U | sortedIndices g U ≤ sortedIndices g (Set.powersetCard.map k c.toEmbedding U)}

theorem slotReps_iff [Finite ι] (c : Equiv.Perm ι) (hinv : Function.Involutive c)
    (hfree : ∀ i, c i ≠ i) (hodd : Odd k) (U : Set.powersetCard ι k) :
    U ∈ slotReps g c k ↔ Set.powersetCard.map k c.toEmbedding U ∉ slotReps g c k := by
  let f := Set.powersetCard.map k c.toEmbedding
  have h : f U ≠ U := fun he => RSFBase.map_ne_of_odd c hinv hfree U.val
    (by rwa [Set.powersetCard.card_eq]) (congrArg Subtype.val he)
  have hinv' : Function.Involutive f := RSFBase.subset_map_involutive c hinv k
  change sortedIndices g U ≤ sortedIndices g (f U) ↔
    ¬ sortedIndices g (f U) ≤ sortedIndices g (f (f U))
  rw [hinv', not_le]
  exact ⟨fun hle => hle.lt_of_ne (fun he => h (sortedIndices_injective g he.symm)), LT.lt.le⟩

end Labels

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m)))

include hm in
/-- Evaluation in any set containing exactly one embedding of each conjugate pair. -/
theorem slotAlgebraOfReps
    (c : Equiv.Perm (Roots (trinomial m))) (hinv : Function.Involutive c)
    (e : Set.powersetCard (Roots (trinomial m)) T.card ≃ (rootField (trinomial m) T →ₐ[ℚ] ℂ))
    (hec : ∀ U, (starRingEnd ℂ).toRatAlgHom.comp (e U) =
        e (Set.powersetCard.map T.card c.toEmbedding U))
    (A : Set (Set.powersetCard (Roots (trinomial m)) T.card))
    (hA : ∀ U, U ∈ A ↔ Set.powersetCard.map T.card c.toEmbedding U ∉ A) :
    Nat.card A = m.choose T.card / 2 ∧
      ∃ E : (rootField (trinomial m) T ⊗[ℚ] ℝ) ≃ₐ[ℝ] (A → ℂ),
        ∀ (x : rootField (trinomial m) T) (r : ℝ) (i : A),
          E (x ⊗ₜ[ℚ] r) i = (r : ℂ) * e i.val x := by
  let _ : NumberField (rootField (trinomial m) T) := NumberField.mk
  have hi := RSFBase.subset_map_involutive c hinv T.card
  refine ⟨?_, RSFBase.realTensorOfReps _ hi A hA e hec⟩
  have h := RSFBase.card_representatives _ hi A hA
  rw [Set.powersetCard.card, root_count hm] at h
  omega

include hm hev in
/-- At an odd level, label roots by angle and choose the lexicographically first tuple
in each conjugate pair. The corresponding embeddings give the real algebra isomorphism. -/
theorem slotAlgebra (hodd : Odd T.card) (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    ∃ (g : Fin m ≃ Roots p) (c : Equiv.Perm (Roots p))
        (e : Set.powersetCard (Roots p) T.card ≃ (rootField p T →ₐ[ℚ] ℂ)),
      (∀ i, sectorCenter m (j (root p (g i))) = indexedCenter i ∧ c (g i) = g i.rev) ∧
      (∀ U n, e U (subsetESymmIn ℚ (root p) T n) = j (subsetESymm (root p) U.val n)) ∧
      let A := slotReps g c T.card
      Nat.card A = m.choose T.card / 2 ∧
        ∃ E : (rootField p T ⊗[ℚ] ℝ) ≃ₐ[ℝ] (A → ℂ),
          ∀ (x : rootField p T) (r : ℝ) (i : A),
            E (x ⊗ₜ[ℚ] r) i = (r : ℂ) * e i.val x := by
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  obtain ⟨_, _, e, he⟩ := embeddings hm hev T j
  obtain ⟨c, hinv, hfree, hc, hec⟩ := embeddingConjugation hm hev T j e (fun U => (he U).1)
  refine ⟨g, c, e, fun i => ⟨(hg i).2, ?_⟩, fun U => (he U).1, ?_⟩
  · exact distinct _ (j.injective ((hc (g i)).symm.trans (hg i).1))
  · exact slotAlgebraOfReps hm T c hinv e (fun U => (hec U).1)
      (slotReps g c T.card) (slotReps_iff g c hinv hfree hodd)

end RSF

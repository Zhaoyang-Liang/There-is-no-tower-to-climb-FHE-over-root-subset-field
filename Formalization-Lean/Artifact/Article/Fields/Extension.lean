import Artifact.Article.Fields.RootConjugation
import Artifact.Article.Fields.Galois
import Artifact.Support.RootSubsetFields.CompositumFormula
import Artifact.Support.RootSubsetFields.ConjugateClosure
import Artifact.Support.RootSubsetFields.Conjugation
import Artifact.Support.Combinatorics.ReplacementBounds

/-! # Conjugation-stable extensions and adjacent subsets of trinomial roots -/

namespace RSF

open RootSubsetFields RSFBase
open scoped ComplexConjugate Classical

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m)

include hm hev

/-- One conjugation permutation serves all odd levels below half the number of roots.
The relative degree is given by the number of roots replaced under conjugation. -/
theorem conjugateExtension (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    ∃ c : Equiv.Perm (Roots p), Function.Involutive c ∧ (∀ i, c i ≠ i) ∧
      (∀ i, conj (j (root p i)) = j (root p (c i))) ∧
      ∀ (T : Finset (Roots p)), Odd T.card → 2 * T.card < m →
        let K := (rootField p T).map j
        let C := K.map (starRingEnd ℂ).toRatAlgHom
        let u := (T \ T.map c.toEmbedding).card
        0 < u ∧ u ≤ T.card ∧
        IsLeast {L : IntermediateField ℚ ℂ | K ≤ L ∧ L.map (starRingEnd ℂ).toRatAlgHom = L}
          (K ⊔ C) ∧
        compositumDegree K C = T.card.choose u * (m - T.card).choose u ∧
        m - T.card ≤ compositumDegree K C ∧
        ¬ C ≤ K ⊔ IntermediateField.adjoin ℚ {Complex.I} := by
  intro p
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  obtain ⟨c, hinv, hfree, hc⟩ := rootConjugation hm hev j
  refine ⟨c, hinv, hfree, hc, ?_⟩
  intro T hodd hsmall K C u
  have hu : 0 < u := by
    apply Finset.card_pos.mpr
    apply Finset.sdiff_nonempty.mpr
    intro hs
    exact map_ne_of_odd c hinv hfree T hodd
      (Finset.eq_of_subset_of_card_le hs (Finset.card_map _).le).symm
  have huk : u ≤ T.card := Finset.card_le_card Finset.sdiff_subset
  have hd : compositumDegree K C = T.card.choose u * (m - T.card).choose u := by
    have hC : C = (rootField p (T.map c.toEmbedding)).map j :=
      map_conj_subsetField (root p) j c hc T
    rw [hC, compositumDegree_map]
    exact (compositumDegree_eq_choose (action p) (acts p) (distinct p)
      (trinomial_full_action hm hev) T _ (Finset.card_map _).symm).trans
        (by rw [root_count hm])
  have hl : m - T.card ≤ compositumDegree K C :=
    (replacement_bound hsmall hu huk).trans_eq hd.symm
  refine ⟨hu, huk, conjugate_compositum_isLeast K, hd, hl, fun h => ?_⟩
  have hle := hl.trans (compositumDegree_le_two_of_le_adjoin_I K C h)
  obtain ⟨n, hn⟩ := hev
  omega

/-- The minimum is attained over the actual complex embeddings of the reference field. -/
theorem conjugateExtension_minimum (T : Finset (Roots (trinomial m))) (hodd : Odd T.card)
    (hk : 3 ≤ T.card) (hlarge : 2 * T.card ^ 2 ≤ m) :
    IsLeast (Set.range fun e : rootField (trinomial m) T →ₐ[ℚ] ℂ =>
      compositumDegree e.fieldRange (e.fieldRange.map (starRingEnd ℂ).toRatAlgHom))
      (T.card * (m - T.card)) := by
  let j : (trinomial m).SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨_, _, e, he⟩ := embeddings hm hev T j
  obtain ⟨c, hinv, hfree, _, hc⟩ := conjugateExtension hm hev j
  have hs : 2 * T.card < m := by
    have := Nat.mul_le_mul_right T.card hk
    rw [Nat.pow_two] at hlarge
    omega
  have hs' : T.card < Nat.card (Roots (trinomial m)) := by rw [root_count hm]; omega
  have hd (U : Set.powersetCard (Roots (trinomial m)) T.card) :
      let u := (U.val \ U.val.map c.toEmbedding).card
      0 < u ∧ u ≤ T.card ∧
      compositumDegree (e U).fieldRange ((e U).fieldRange.map (starRingEnd ℂ).toRatAlgHom) =
        T.card.choose u * (m - T.card).choose u := by
    have hU : U.val.card = T.card := U.property
    obtain ⟨hpos, hle, _, hd', _⟩ := hc U.val (hU.symm ▸ hodd) (by rw [hU]; exact hs)
    rw [(he U).2]
    exact ⟨hpos, hle.trans_eq hU, hd'.trans (by rw [hU])⟩
  constructor
  · obtain ⟨U, hu⟩ := exists_one_replacement c hinv hfree hodd hs'
    exact ⟨e U, (hd U).2.2.trans (by rw [hu, Nat.choose_one_right, Nat.choose_one_right])⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨U, rfl⟩ := e.surjective f
    exact (replacement_min_bound hk hlarge (hd U).1 (hd U).2.1).trans_eq (hd U).2.2.symm

/-- A single replacement generates the compositum by adjoining the two involved roots. -/
theorem singleReplacement (T : Finset (Roots (trinomial m))) {a b : Roots (trinomial m)}
    (ha : a ∈ T) (hb : b ∉ T) :
    let p := trinomial m
    let K := rootField p T
    let K' := rootField p (insert b (T.erase a))
    let L := K ⊔ IntermediateField.adjoin ℚ {root p a, root p b}
    L = K ⊔ K' ∧ K.relfinrank L = T.card * (m - T.card) ∧
      K'.relfinrank L = T.card * (m - T.card) := by
  intro p
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  have h := relfinrank_neighbor (action p) (acts p) (distinct p)
    (trinomial_full_action hm hev) ha hb
  rw [root_count hm] at h
  exact h

/-- If the new subset is the conjugate subset, this same field is the least stable extension. -/
theorem singleReplacement_conjugate (T : Finset (Roots (trinomial m)))
    {a b : Roots (trinomial m)} (ha : a ∈ T) (hb : b ∉ T)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) (c : Equiv.Perm (Roots (trinomial m)))
    (hc : ∀ i, conj (j (root (trinomial m) i)) = j (root (trinomial m) (c i)))
    (hr : insert b (T.erase a) = T.map c.toEmbedding) :
    let p := trinomial m
    let K := (rootField p T).map j
    K ⊔ IntermediateField.adjoin ℚ {j (root p a), j (root p b)} =
      K ⊔ K.map (starRingEnd ℂ).toRatAlgHom := by
  intro p K
  have h := congrArg (IntermediateField.map j) (singleReplacement hm hev T ha hb).1
  rw [IntermediateField.map_sup, IntermediateField.map_sup, IntermediateField.adjoin_map,
    Set.image_insert_eq, Set.image_singleton, hr] at h
  rw [show K.map (starRingEnd ℂ).toRatAlgHom = (rootField p (T.map c.toEmbedding)).map j from
    map_conj_subsetField (root p) j c hc T]
  exact h

end RSF

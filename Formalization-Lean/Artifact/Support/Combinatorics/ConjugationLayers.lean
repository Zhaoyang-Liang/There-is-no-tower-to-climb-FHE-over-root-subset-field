import Artifact.Support.Combinatorics.PairSlices
import Artifact.Support.Combinatorics.ReplacementDistance
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card

/-! # Counting subsets at a prescribed distance from their conjugate -/

namespace RSFBase
open Finset
variable {ι : Type*} [DecidableEq ι] {n j s k : ℕ} (e : Fin n × Bool ≃ ι)

def singlePairs (T : Finset ι) : Finset (Fin n) :=
  (pairSlice e T false \ pairSlice e T true) ∪ (pairSlice e T true \ pairSlice e T false)

def fullPairs (T : Finset ι) : Finset (Fin n) := pairSlice e T false ∩ pairSlice e T true

def falseSingles (T : Finset ι) : Finset (Fin n) := pairSlice e T false \ pairSlice e T true

theorem card_singlePairs (T : Finset ι) :
    (singlePairs e T).card = (pairSlice e T false \ pairSlice e T true).card +
      (pairSlice e T true \ pairSlice e T false).card := by
  apply card_union_of_disjoint
  rw [Finset.disjoint_left]
  exact fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1

theorem card_singlePairs_add_full (T : Finset ι) :
    (singlePairs e T).card + 2 * (fullPairs e T).card = T.card := by
  rw [card_singlePairs, ← card_pairSlice e T, fullPairs]
  have hl := card_sdiff_add_card_inter (pairSlice e T false) (pairSlice e T true)
  have hr := card_sdiff_add_card_inter (pairSlice e T true) (pairSlice e T false)
  rw [inter_comm (pairSlice e T true)] at hr
  omega

/-- Pick s singles, then j full pairs from the complement and an orientation
for every single. The chosen orientation set records the false entries. -/
abbrev PairChoices (n s j : ℕ) :=
  Σ S : ↥((univ : Finset (Fin n)).powersetCard s),
    ↥(S.valᶜ.powersetCard j) × ↥(S.val.powerset)

theorem card_pairChoices (n s j : ℕ) :
    Nat.card (PairChoices n s j) = 2 ^ s * n.choose s * (n - s).choose j := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hc (S : ↥((univ : Finset (Fin n)).powersetCard s)) :
      Fintype.card (↥(S.valᶜ.powersetCard j) × ↥(S.val.powerset)) =
        (n - s).choose j * 2 ^ s := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_powersetCard,
      card_powerset, card_compl, Fintype.card_fin, (mem_powersetCard.mp S.property).2]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ac_rfl

/-- The subset specified by one choice of single pairs, full pairs and orientations. -/
def PairChoices.subset (w : PairChoices n s j) : Finset ι :=
  mergeSlices e (w.2.1.val ∪ w.2.2.val) (w.2.1.val ∪ (w.1.val \ w.2.2.val))

theorem PairChoices.decode (w : PairChoices n s j) :
    singlePairs e (w.subset e) = w.1.val ∧ fullPairs e (w.subset e) = w.2.1.val ∧
      falseSingles e (w.subset e) = w.2.2.val := by
  rcases w with ⟨⟨S, _⟩, ⟨p, hp⟩, ⟨f, hf⟩⟩
  have hp' : p ⊆ Sᶜ := (mem_powersetCard.mp hp).1
  have hf' : f ⊆ S := mem_powerset.mp hf
  simp only [PairChoices.subset, singlePairs, fullPairs, falseSingles,
    pairSlice_merge_false, pairSlice_merge_true]
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_sdiff, mem_union, mem_inter] <;>
    have h₁ : x ∈ p → x ∉ S := fun h => mem_compl.mp (hp' h) <;>
    have h₂ : x ∈ f → x ∈ S := fun h => hf' h <;> tauto

theorem pairSlices_from_choices (T : Finset ι) :
    mergeSlices e (fullPairs e T ∪ falseSingles e T)
      (fullPairs e T ∪ (singlePairs e T \ falseSingles e T)) = T := by
  apply pairSlice_ext e <;>
    simp only [pairSlice_merge_false, pairSlice_merge_true, fullPairs, singlePairs, falseSingles] <;>
    ext x <;> simp only [mem_sdiff, mem_union, mem_inter] <;> tauto

theorem PairChoices.subset_injective :
    Function.Injective (PairChoices.subset (s := s) (j := j) e) := by
  intro w w' he
  have hw := w.decode e
  rw [he] at hw
  have hw' := w'.decode e
  rcases w with ⟨⟨S, hs⟩, ⟨p, hp⟩, ⟨f, hf⟩⟩
  rcases w' with ⟨⟨S', hs'⟩, ⟨p', hp'⟩, ⟨f', hf'⟩⟩
  have e₁ : S = S' := hw.1.symm.trans hw'.1
  have e₂ : p = p' := hw.2.1.symm.trans hw'.2.1
  have e₃ : f = f' := hw.2.2.symm.trans hw'.2.2
  subst S' p' f'
  rfl

variable (c : Equiv.Perm ι) (hinv : Function.Involutive c)
    (he : ∀ i, e (i, true) = c (e (i, false)))

/-- All labelled subsets at one exact distance from their conjugate. -/
def conjugationLayer (k s : ℕ) : Set (Set.powersetCard ι k) :=
  {T | replacementDistance T (subsetConjugation k c T) = s}

include hinv he in
theorem mem_conjugationLayer_iff (T : Set.powersetCard ι k) :
    T ∈ conjugationLayer c k s ↔ (singlePairs e T.val).card = s := by
  change (T.val \ T.val.map c.toEmbedding).card = s ↔ _
  rw [card_sdiff_conj_pairSlice e c hinv he, card_singlePairs]

include hinv he in
theorem ncard_conjugationLayer_eq (hk : k = s + 2 * j) :
    (conjugationLayer c k s).ncard = 2 ^ s * n.choose s * (n - s).choose j := by
  let f : PairChoices n s j → ↥(conjugationLayer c k s) := fun w =>
    ⟨⟨w.subset e, Set.powersetCard.mem_iff.mpr (by
      rw [← card_singlePairs_add_full e, (w.decode e).1, (w.decode e).2.1,
        (mem_powersetCard.mp w.1.property).2, (mem_powersetCard.mp w.2.1.property).2, hk])⟩,
      (mem_conjugationLayer_iff e c hinv he _).mpr (by
        change (singlePairs e (w.subset e)).card = _
        rw [(w.decode e).1, (mem_powersetCard.mp w.1.property).2])⟩
  have hi : Function.Injective f := fun _ _ h =>
    PairChoices.subset_injective e (congrArg (fun t => t.val.val) h)
  have hs : Function.Surjective f := by
    rintro ⟨T, hT⟩
    have hs := (mem_conjugationLayer_iff e c hinv he T).mp hT
    have hp : (fullPairs e T.val).card = j := by
      have h := card_singlePairs_add_full e T.val
      rw [Set.powersetCard.card_eq, hs] at h
      omega
    have hps : fullPairs e T.val ⊆ (singlePairs e T.val)ᶜ := by
      intro i
      simp only [fullPairs, singlePairs, mem_inter, mem_union, mem_sdiff, mem_compl]
      tauto
    have hfs : falseSingles e T.val ⊆ singlePairs e T.val := subset_union_left
    exact ⟨⟨⟨singlePairs e T.val, mem_powersetCard.mpr ⟨subset_univ _, hs⟩⟩,
      ⟨fullPairs e T.val, mem_powersetCard.mpr ⟨hps, hp⟩⟩,
      ⟨falseSingles e T.val, mem_powerset.mpr hfs⟩⟩,
      Subtype.ext (Subtype.ext (pairSlices_from_choices e T.val))⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), card_pairChoices]

include hinv in
/-- Count all labelled subsets before identifying opposite orientations. -/
theorem ncard_conjugationLayer [Finite ι] (hfree : ∀ x, c x ≠ x)
    (hs : s ≤ k) :
    (conjugationLayer c k s).ncard =
      if s % 2 = k % 2 then
        2 ^ s * (Nat.card ι / 2).choose s * (Nat.card ι / 2 - s).choose ((k - s) / 2)
      else 0 := by
  obtain ⟨e, he⟩ := pairs_of_involution c hinv hfree
  split
  · exact ncard_conjugationLayer_eq e c hinv he (by omega)
  · have h : conjugationLayer c k s = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro T hT
      have h := card_singlePairs_add_full e T.val
      rw [Set.powersetCard.card_eq, (mem_conjugationLayer_iff e c hinv he T).mp hT] at h
      omega
    rw [h, Set.ncard_empty]

end RSFBase

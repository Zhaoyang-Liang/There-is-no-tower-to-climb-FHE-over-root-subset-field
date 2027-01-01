import Artifact.Support.Combinatorics.OrientedSubsets
import Mathlib.Data.Set.Card

/-! # Sharp diameters for conjugation-completed families of odd subsets -/

namespace RSFBase
open Set
variable {ι α : Type*} [DecidableEq ι] {n j k r l : ℕ}

/-- The diameter test uses all orientations of the selected representatives. -/
def completedDiameterLE (c : Equiv.Perm ι) (D : Set (powersetCard ι k)) (r : ℕ) : Prop :=
  ∀ T ∈ D ∪ subsetConjugation k c '' D, ∀ U ∈ D ∪ subsetConjugation k c '' D,
    replacementDistance T U ≤ r

/-- Cardinalities attained by representative families of completed diameter at most r. -/
def slotSizes (c : Equiv.Perm ι) (R : Set (powersetCard ι k)) (r : ℕ) : Set ℕ :=
  {s | ∃ D ⊆ R, completedDiameterLE c D r ∧ D.ncard = s}

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

section Paired
variable (e : Fin n × Bool ≃ ι) (c : Equiv.Perm ι) (hinv : Function.Involutive c)
    (he : ∀ i, e (i, true) = c (e (i, false)))
    {R : Set (powersetCard ι (2 * j + 1))}
    (hR : ∀ T, T ∈ R ↔ subsetConjugation (2 * j + 1) c T ∉ R)

include hinv he hR

/-- Each family of labels satisfying the distance condition gives just as many
slots for any choice of one representative per conjugate pair. -/
theorem LayerFamily.realize (F : LayerFamily α (Fin n) j) (hd : ∀ i l, F.farDistance i l ≤ r) :
    Nat.card α ∈ slotSizes c R r := by
  classical
  have hor (i : α) : ∃ b, F.oriented e i b ∈ R := by
    by_cases h : F.oriented e i false ∈ R
    · exact ⟨false, h⟩
    rw [hR, F.conj_oriented e c hinv he, not_not] at h
    exact ⟨true, h⟩
  choose b hb using hor
  let f := fun i => F.oriented e i (b i)
  have hi : Function.Injective f := fun _ _ h => (F.oriented_injective e h).1
  refine ⟨range f, ?_, ?_, ncard_range_of_injective hi⟩
  · rintro _ ⟨i, rfl⟩
    exact hb i
  have hw {T} (h : T ∈ range f ∪ subsetConjugation (2 * j + 1) c '' range f) :
      ∃ i b, T = F.oriented e i b := by
    rcases h with ⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩
    · exact ⟨i, b i, rfl⟩
    · exact ⟨i, !(b i), F.conj_oriented e c hinv he _ _⟩
  intro T hT U hU
  obtain ⟨i, a, rfl⟩ := hw hT
  obtain ⟨l, d, rfl⟩ := hw hU
  exact (F.distance_le_farDistance e i l a d).trans (hd i l)

/-- Conversely, each selected representative at depth at most two gives an
edge of the two adjacent layers. Both orientations are available for testing. -/
theorem layerFamily_of_diameter (hr : r ≤ 2) {D : Set (powersetCard ι (2 * j + 1))}
    (hD : D ⊆ R) (hd : completedDiameterLE c D r) :
    ∃ F : LayerFamily D (Fin n) j, ∀ i l, F.farDistance i l ≤ r := by
  classical
  let C := subsetConjugation (2 * j + 1) c
  have hT (i : D) : replacementDistance i.val (C i.val) ≤ 2 :=
    (hd _ (Or.inl i.property) _ (Or.inr ⟨_, i.property, rfl⟩)).trans hr
  choose p x b hp hx heq using fun i : D =>
    exists_orientedSubset e c hinv he (powersetCard.card_eq i.val) (hT i)
  have hi : Function.Injective (fun i : D => (p i, x i)) := by
    intro i l h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    by_cases hb : b i = b l
    · exact Subtype.ext (Subtype.ext (by rw [heq i, heq l, h₁, h₂, hb]))
    have hb' : b l = !(b i) := bool_eq_not_of_ne (Ne.symm hb)
    have hc : C i.val = l.val := by
      apply Subtype.ext
      change i.val.val.map c.toEmbedding = l.val.val
      rw [heq i, heq l, h₁, h₂, hb', map_orientedSubset e c hinv he]
    exact ((hR _).mp (hD i.property) (hc.symm ▸ hD l.property)).elim
  let F : LayerFamily D (Fin n) j := ⟨p, x, hp, hx, hi⟩
  have hw (i : D) (a : Bool) : F.oriented e i a ∈ D ∪ C '' D := by
    by_cases hb : a = b i
    · have he' : F.oriented e i a = i.val := Subtype.ext (by rw [hb]; exact (heq i).symm)
      exact Or.inl (he'.symm ▸ i.property)
    · have hb' : a = !(b i) := bool_eq_not_of_ne hb
      refine Or.inr ⟨_, i.property, ?_⟩
      apply Subtype.ext
      change i.val.val.map c.toEmbedding = _
      rw [heq, map_orientedSubset e c hinv he, hb']
      rfl
  refine ⟨F, fun i l => ?_⟩
  rw [← F.distance_opposite e i l false]
  exact hd _ (hw _ _) _ (hw _ _)

/-- Sharp capacities in the lower half of the subset lattice. -/
theorem paired_slot_capacity (hj : 2 * j + 1 ≤ n) :
    IsGreatest (slotSizes c R 1) (n - j) ∧ IsGreatest (slotSizes c R 2) n := by
  classical
  let _ : Fintype ι := Fintype.ofEquiv _ e
  have hc : j ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨p, _, hp⟩ := Finset.exists_subset_card_eq hc
  subst j
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show p.card < (Finset.univ : Finset (Fin n)).card by simp; omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := (LayerFamily.star p).realize e c hinv he hR (r := 1) fun i l =>
      ((LayerFamily.star p).farDistance_le_one_iff i l).mpr
        ⟨LayerFamily.star_cross p i l, LayerFamily.star_cross p l i⟩
    rwa [Nat.card_eq_fintype_card, LayerFamily.star_card, Fintype.card_fin] at h
  · rintro _ ⟨D, hD, hd, rfl⟩
    obtain ⟨F, hF⟩ := layerFamily_of_diameter e c hinv he hR (by decide : 1 ≤ 2) hD hd
    have hu := F.card_le_of_all_cross (by simpa using hj)
      fun i l => ((F.farDistance_le_one_iff i l).mp (hF i l)).1
    rwa [← Nat.card_eq_fintype_card (α := D), Nat.card_coe_set_eq, Fintype.card_fin] at hu
  · have h := (LayerFamily.doubleStar p y hy).realize e c hinv he hR (r := 2) fun i l =>
      ((LayerFamily.doubleStar p y hy).farDistance_le_two_iff i l).mpr
        (LayerFamily.doubleStar_cross p y hy i l)
    rwa [Nat.card_fin] at h
  · rintro _ ⟨D, hD, hd, rfl⟩
    obtain ⟨F, hF⟩ := layerFamily_of_diameter e c hinv he hR le_rfl hD hd
    have hu := F.card_le_of_cross fun i l => (F.farDistance_le_two_iff i l).mp (hF i l)
    rwa [← Nat.card_eq_fintype_card (α := D), Nat.card_coe_set_eq, Fintype.card_fin] at hu

end Paired

section Complement
variable [Fintype ι] (c : Equiv.Perm ι) (h : l + k = Fintype.card ι)

include h in
theorem subsetConjugation_compl (T : powersetCard ι k) :
    subsetConjugation l c (powersetCard.compl h T) =
      powersetCard.compl h (subsetConjugation k c T) := by
  apply Subtype.ext
  rw [subsetConjugation_apply, subsetConjugation_apply, powersetCard.val_map,
    powersetCard.coe_compl, powersetCard.coe_compl, powersetCard.val_map]
  ext x
  obtain ⟨y, rfl⟩ := c.surjective x
  rw [← Equiv.toEmbedding_apply, Finset.mem_map', Finset.mem_compl, Finset.mem_compl,
    Finset.mem_map']

include h in
theorem replacementDistance_compl (T U : powersetCard ι k) :
    replacementDistance (powersetCard.compl h T) (powersetCard.compl h U) =
      replacementDistance T U := by
  rw [replacementDistance_symm T, replacementDistance, replacementDistance,
    powersetCard.coe_compl, powersetCard.coe_compl]
  congr 1
  ext x
  simp [and_comm]

include h in
private theorem slotSizes_compl_subset (R : Set (powersetCard ι k)) (r : ℕ) :
    slotSizes c R r ⊆ slotSizes c (powersetCard.compl h '' R) r := by
  rintro s ⟨D, hD, hd, rfl⟩
  let E := powersetCard.compl h
  refine ⟨E '' D, Set.image_mono hD, ?_, Set.ncard_image_of_injective D E.injective⟩
  have hmem {T} (hT : T ∈ E '' D ∪ subsetConjugation l c '' (E '' D)) :
      ∃ x ∈ D ∪ subsetConjugation k c '' D, E x = T := by
    rcases hT with ⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨_, Or.inr ⟨x, hx, rfl⟩, (subsetConjugation_compl c h x).symm⟩
  intro T hT U hU
  obtain ⟨x, hx, rfl⟩ := hmem hT
  obtain ⟨y, hy, rfl⟩ := hmem hU
  exact (replacementDistance_compl h x y).trans_le (hd x hx y hy)

include h in
theorem slotSizes_compl (R : Set (powersetCard ι k)) (r : ℕ) :
    slotSizes c (powersetCard.compl h '' R) r = slotSizes c R r := by
  refine Set.Subset.antisymm ?_ (slotSizes_compl_subset c h R r)
  have hs := slotSizes_compl_subset c ((Nat.add_comm k l).trans h)
    (powersetCard.compl h '' R) r
  have heq : powersetCard.compl ((Nat.add_comm k l).trans h) '' (powersetCard.compl h '' R) = R :=
    Equiv.symm_image_image (powersetCard.compl h) R
  rw [heq] at hs
  exact hs

end Complement

/-- The capacities for min(k, m−k) = 2j+1, including the case k > m/2. -/
theorem odd_slot_capacity [Fintype ι] (c : Equiv.Perm ι) (hinv : Function.Involutive c)
    (hfree : ∀ x, c x ≠ x) (hk : min k (Fintype.card ι - k) = 2 * j + 1)
    {R : Set (powersetCard ι k)} (hR : ∀ T, T ∈ R ↔ subsetConjugation k c T ∉ R) :
    IsGreatest (slotSizes c R 1) (Fintype.card ι / 2 - j) ∧
      IsGreatest (slotSizes c R 2) (Fintype.card ι / 2) := by
  have hp := pairs_of_involution c hinv hfree
  rw [Nat.card_eq_fintype_card] at hp
  obtain ⟨e, he⟩ := hp
  have hj : 2 * j + 1 ≤ Fintype.card ι / 2 := by omega
  by_cases h : k ≤ Fintype.card ι - k
  · rw [min_eq_left h] at hk
    subst k
    exact paired_slot_capacity e c hinv he hR hj
  · have hsum : 2 * j + 1 + k = Fintype.card ι := by omega
    let E := powersetCard.compl hsum
    have hm (T) : E T ∈ E '' R ↔ T ∈ R := by
      change T ∈ E ⁻¹' (E '' R) ↔ T ∈ R
      rw [Set.preimage_image_eq _ E.injective]
    have hs (T) : T ∈ E '' R ↔ subsetConjugation (2 * j + 1) c T ∉ E '' R := by
      obtain ⟨t, rfl⟩ := E.surjective T
      rw [show subsetConjugation (2 * j + 1) c (E t) = E (subsetConjugation k c t)
        from subsetConjugation_compl c hsum t, hm, hm]
      exact hR t
    rw [← slotSizes_compl c hsum R, ← slotSizes_compl c hsum R]
    exact paired_slot_capacity e c hinv he hs hj

end RSFBase

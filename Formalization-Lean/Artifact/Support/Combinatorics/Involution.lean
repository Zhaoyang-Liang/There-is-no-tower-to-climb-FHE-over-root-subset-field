import Mathlib.Data.Set.PowersetCard
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Prod

/-! # Fixed subsets and pairs under an involution without fixed points -/

namespace RSFBase

variable {ι : Type*}

/-- Group the elements into unordered pairs, with one of the two orientations
chosen in each pair. This also works on the empty type. -/
theorem pairs_of_involution [Finite ι] (c : ι → ι) (hinv : Function.Involutive c)
    (hfree : ∀ i, c i ≠ i) :
    ∃ e : Fin (Nat.card ι / 2) × Bool ≃ ι, ∀ i, e (i, true) = c (e (i, false)) := by
  let _ : LinearOrder ι := LinearOrder.lift' (Finite.equivFin ι) (Finite.equivFin ι).injective
  let R := {i : ι // i < c i}
  let f : R × Bool → ι := fun p => if p.2 then c p.1.val else p.1.val
  have inj : Function.Injective f := by
    rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨j, hj⟩, d⟩ h
    cases b <;> cases d <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h
    · subst j; rfl
    · subst i; rw [hinv] at hi; exact (not_lt_of_ge hi.le hj).elim
    · subst j; rw [hinv] at hj; exact (not_lt_of_ge hi.le hj).elim
    · have := hinv.injective h
      subst j
      rfl
  have surj : Function.Surjective f := by
    intro i
    rcases lt_or_gt_of_ne (hfree i) with h | h
    · exact ⟨(⟨c i, by rwa [hinv]⟩, true), hinv i⟩
    · exact ⟨(⟨i, h⟩, false), rfl⟩
  let e := Equiv.ofBijective f ⟨inj, surj⟩
  have hR : Nat.card R = Nat.card ι / 2 := by
    have he := Nat.card_congr e
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at he
    omega
  let b := (Finite.equivFinOfCardEq hR).symm
  exact ⟨(b.prodCongr (Equiv.refl Bool)).trans e, fun _ => rfl⟩

section

variable {n : ℕ} (e : Fin n × Bool ≃ ι)

/-- Take the full pair associated to each index of a finite set. -/
def expandPairs (S : Finset (Fin n)) : Finset ι :=
  (S ×ˢ (Finset.univ : Finset Bool)).map e.toEmbedding

@[simp] theorem card_expandPairs (S : Finset (Fin n)) :
    (expandPairs e S).card = S.card * 2 := by
  simp [expandPairs]

@[simp] theorem mem_expandPairs (S : Finset (Fin n)) (i : Fin n) (b : Bool) :
    e (i, b) ∈ expandPairs e S ↔ i ∈ S := by
  simp [expandPairs]

theorem expandPairs_injective : Function.Injective (expandPairs e) := by
  intro S T h
  ext i
  rw [← mem_expandPairs e S i false, ← mem_expandPairs e T i false, h]

variable (c : Equiv.Perm ι) (hinv : Function.Involutive c)
    (he : ∀ i, e (i, true) = c (e (i, false)))

include hinv he in
/-- Being fixed as a set is equivalent to containing whole pairs. -/
theorem fixed_iff_expandPairs (T : Finset ι) :
    T.map c.toEmbedding = T ↔ ∃ S, expandPairs e S = T := by
  classical
  constructor
  · intro ht
    have hs (i : Fin n) : e (i, false) ∈ T ↔ e (i, true) ∈ T := by
      rw [he i]
      exact (Finset.mem_map' c.toEmbedding (a := e (i, false)) (s := T) |>.symm).trans
        (by rw [ht]; rfl)
    refine ⟨Finset.univ.filter (fun i => e (i, false) ∈ T), ?_⟩
    ext x
    obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective x
    rw [mem_expandPairs, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
    cases b
    · rfl
    · exact hs i
  · rintro ⟨S, rfl⟩
    ext x
    obtain ⟨y, rfl⟩ := c.surjective x
    rw [← Equiv.toEmbedding_apply, Finset.mem_map', Equiv.toEmbedding_apply]
    obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective y
    rw [mem_expandPairs]
    cases b
    · rw [← he i, mem_expandPairs]
    · rw [he i, hinv, mem_expandPairs]

end

variable [Finite ι] (c : Equiv.Perm ι) (hinv : Function.Involutive c) (hfree : ∀ i, c i ≠ i)

include hinv hfree

/-- No odd subset is fixed by a free involution. -/
theorem map_ne_of_odd (T : Finset ι) (hT : Odd T.card) :
    T.map c.toEmbedding ≠ T := by
  obtain ⟨e, he⟩ := pairs_of_involution c hinv hfree
  intro h
  obtain ⟨S, rfl⟩ := (fixed_iff_expandPairs e c hinv he T).mp h
  rw [card_expandPairs, Nat.odd_iff] at hT
  omega

/-- Choosing a fixed k-subset is equivalent to choosing k/2 of the pairs. -/
theorem fixed_subsets_equiv {k : ℕ} (hk : Even k) :
    Nonempty (Set.powersetCard (Fin (Nat.card ι / 2)) (k / 2) ≃
      {T : Set.powersetCard ι k // T.val.map c.toEmbedding = T.val}) := by
  obtain ⟨e, he⟩ := pairs_of_involution c hinv hfree
  let f : Set.powersetCard (Fin (Nat.card ι / 2)) (k / 2) →
      {T : Set.powersetCard ι k // T.val.map c.toEmbedding = T.val} :=
    fun S => ⟨⟨expandPairs e S.val, by
      rw [Set.powersetCard.mem_iff, card_expandPairs, S.property]
      rw [Nat.even_iff] at hk
      omega⟩, (fixed_iff_expandPairs e c hinv he _).mpr ⟨S.val, rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro S U h
    exact Subtype.ext (expandPairs_injective e (congrArg (fun x => x.val.val) h))
  · rintro ⟨⟨T, hT⟩, h⟩
    obtain ⟨S, rfl⟩ := (fixed_iff_expandPairs e c hinv he T).mp h
    rw [Set.powersetCard.mem_iff, card_expandPairs] at hT
    exact ⟨⟨S, Set.powersetCard.mem_iff.mpr (by omega)⟩, rfl⟩

/-- Exact count of fixed k-subsets, including k = 0 and k larger than the ground set. -/
theorem card_fixed_subsets (k : ℕ) :
    Nat.card {T : Set.powersetCard ι k // T.val.map c.toEmbedding = T.val} =
      if Even k then (Nat.card ι / 2).choose (k / 2) else 0 := by
  split
  · next hk =>
      obtain ⟨e⟩ := fixed_subsets_equiv c hinv hfree hk
      rw [← Nat.card_congr e, Set.powersetCard.card, Nat.card_fin]
  · next hk =>
      apply Nat.card_eq_zero.mpr
      left
      refine ⟨fun T => map_ne_of_odd c hinv hfree T.val.val ?_ T.property⟩
      rw [Set.powersetCard.card_eq]
      exact Nat.not_even_iff_odd.mp hk

omit hfree [Finite ι] in
/-- The induced map on k-subsets is again an involution. -/
theorem subset_map_involutive (k : ℕ) :
    Function.Involutive (Set.powersetCard.map k c.toEmbedding) := by
  intro T
  have h : c.toEmbedding.trans c.toEmbedding = Function.Embedding.refl ι :=
    Function.Embedding.ext hinv
  apply Subtype.ext
  rw [Set.powersetCard.val_map, Set.powersetCard.val_map, Finset.map_map, h]
  simp

/-- Odd k-subsets split into exactly binomial(m,k)/2 pairs exchanged by c. -/
theorem odd_subset_pairs {k : ℕ} (hk : Odd k) :
    ∃ e : Fin ((Nat.card ι).choose k / 2) × Bool ≃ Set.powersetCard ι k,
      ∀ i, (e (i, true)).val = (e (i, false)).val.map c.toEmbedding := by
  have hfree' (T : Set.powersetCard ι k) :
      Set.powersetCard.map k c.toEmbedding T ≠ T := by
    intro he
    exact map_ne_of_odd c hinv hfree T.val (by rwa [Set.powersetCard.card_eq])
      (congrArg Subtype.val he)
  have h := pairs_of_involution _ (subset_map_involutive c hinv k) hfree'
  rw [Set.powersetCard.card] at h
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i => congrArg Subtype.val (he i)⟩

end RSFBase

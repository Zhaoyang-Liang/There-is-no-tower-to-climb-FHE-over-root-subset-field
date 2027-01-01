import Artifact.Support.Combinatorics.GridCompletion
import Mathlib.Order.Hom.PowersetCard

/-! # Grid packing by positions in a completed subset

The two label subsets are independent. Their intersection records shared
indices, and the complement of their union records padding.
-/

namespace RSFBase.GridPacking
open Set Set.powersetCard

variable {m k a b : ℕ}

/-- A stage holds two subsets of the same ambient set. They may overlap. -/
abbrev Grid (m a b : ℕ) := powersetCard (Fin m) a × powersetCard (Fin m) b

/-- An array label followed by a position in that array. -/
abbrev Slot (m k a b : ℕ) := Grid k a b × powersetCard (Fin m) k

theorem card_grid (m a b : ℕ) : Nat.card (Grid m a b) = m.choose a * m.choose b := by
  rw [Grid, Nat.card_prod, powersetCard.card, powersetCard.card, Nat.card_fin]

theorem card_labels (hab : a + b = k) : Nat.card (Grid k a b) = (k.choose a) ^ 2 := by
  rw [card_grid, ← Nat.choose_symm_of_eq_add hab.symm, sq]

/-- Positions in the increasing enumeration that belong to the selected set. -/
def positions (T : powersetCard (Fin m) k) (S : Finset (Fin m)) : Finset (Fin k) :=
  Finset.univ.filter fun r => ofFinEmbEquiv.symm T r ∈ S

@[simp] theorem mem_positions (T : powersetCard (Fin m) k) (S : Finset (Fin m)) (r : Fin k) :
    r ∈ positions T S ↔ ofFinEmbEquiv.symm T r ∈ S := by
  simp [positions]

theorem map_positions (T : powersetCard (Fin m) k) {S : Finset (Fin m)} (hs : S ⊆ T.val) :
    (positions T S).map (ofFinEmbEquiv.symm T).toEmbedding = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_positions T S i).mp hi
  · intro hx
    obtain ⟨i, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem T x).mpr (hs hx)
    exact Finset.mem_map.mpr ⟨i, (mem_positions T S i).mpr hx, rfl⟩

/-- Recording positions preserves the cardinality of a subset. -/
def labelPart (T : powersetCard (Fin m) k) (S : powersetCard (Fin m) a) (hs : S.val ⊆ T.val) :
    powersetCard (Fin k) a :=
  ⟨positions T S.val, by
    change (positions T S.val).card = a
    rw [← Finset.card_map (ofFinEmbEquiv.symm T).toEmbedding, map_positions T hs]
    exact S.prop⟩

theorem recover_part (T : powersetCard (Fin m) k) (S : powersetCard (Fin m) a)
    (hs : S.val ⊆ T.val) :
    powersetCard.map a (ofFinEmbEquiv.symm T).toEmbedding (labelPart T S hs) = S :=
  Subtype.ext (map_positions T hs)

theorem union_card_le (hab : a + b = k) (x : Grid m a b) : (x.1.val ∪ x.2.val).card ≤ k :=
  (Finset.card_union_le _ _).trans_eq (by rw [powersetCard.card_eq, powersetCard.card_eq, hab])

/-- Array position determined by completing the union. -/
def position (hk : k ≤ m) (hab : a + b = k) (x : Grid m a b) : powersetCard (Fin m) k :=
  complete hk _ (union_card_le hab x)

/-- Store the two lists of positions separately, even where they overlap. -/
def label (hk : k ≤ m) (hab : a + b = k) (x : Grid m a b) : Grid k a b :=
  let hs := subset_complete hk _ (union_card_le hab x)
  (labelPart (position hk hab x) x.1 (Finset.subset_union_left.trans hs),
    labelPart (position hk hab x) x.2 (Finset.subset_union_right.trans hs))

/-- Read the original indices using just the label and the completed subset. -/
def recover (z : Slot m k a b) : Grid m a b :=
  (powersetCard.map a (ofFinEmbEquiv.symm z.2).toEmbedding z.1.1,
    powersetCard.map b (ofFinEmbEquiv.symm z.2).toEmbedding z.1.2)

theorem recover_label_position (hk : k ≤ m) (hab : a + b = k) (x : Grid m a b) :
    recover (label hk hab x, position hk hab x) = x :=
  let hs := subset_complete hk _ (union_card_le hab x)
  Prod.ext (recover_part _ _ (Finset.subset_union_left.trans hs))
    (recover_part _ _ (Finset.subset_union_right.trans hs))

/-- Distinct grid entries are assigned distinct slots. -/
def packing (hk : k ≤ m) (hab : a + b = k) : Grid m a b ↪ Slot m k a b where
  toFun x := (label hk hab x, position hk hab x)
  inj' := Function.LeftInverse.injective (g := recover) (recover_label_position hk hab)

@[simp] theorem recover_packing (hk : k ≤ m) (hab : a + b = k) (x : Grid m a b) :
    recover (packing hk hab x) = x := recover_label_position hk hab x

@[simp] theorem packing_snd (hk : k ≤ m) (hab : a + b = k) (x : Grid m a b) :
    (packing hk hab x).2 = position hk hab x := rfl

private theorem complete_congr (hk : k ≤ m) {s t : Finset (Fin m)} (hs : s.card ≤ k)
    (ht : t.card ≤ k) (he : s = t) : complete hk s hs = complete hk t ht := by
  subst t
  rfl

/-- Changing an input column into an output row preserves locality, even
if that index already occurred in the other subset. -/
theorem position_adjacent (hk : k ≤ m) (hin : a + (b + 1) = k) (hout : a + 1 + b = k)
    (y : Grid m (a + 1) b) (x : Grid m a (b + 1)) {i j : Fin m}
    (hi : y.1.val = insert i x.1.val) (hj : x.2.val = insert j y.2.val) :
    replacementDistance (position hk hout y) (position hk hin x) ≤ 1 := by
  let D := x.1.val ∪ y.2.val
  have hy : y.1.val ∪ y.2.val = insert i D := by rw [hi, Finset.insert_union]
  have hx : x.1.val ∪ x.2.val = insert j D := by rw [hj, Finset.union_insert]
  have hiy : (insert i D).card ≤ k := hy ▸ union_card_le hout y
  have hjx : (insert j D).card ≤ k := hx ▸ union_card_le hin x
  rw [position, position, complete_congr hk _ hiy hy, complete_congr hk _ hjx hx]
  exact replacementDistance_complete_insert hk D i j hiy hjx

end RSFBase.GridPacking

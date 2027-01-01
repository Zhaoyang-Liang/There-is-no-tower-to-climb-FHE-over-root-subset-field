import Mathlib.Order.Hom.PowersetCard

/-! # Families of separated offsets

Keep an initial segment of consecutive positive offsets, then choose one
point from each of several disjoint blocks of length L. Inserting zero
gives subsets of fixed size with a distinguished element.
-/

namespace RSFBase

variable {k m n L : ℕ}

/-- The chosen block length is positive and comparable to m / k. -/
theorem offsetFamily_scale (hk : 2 ≤ k) (hm : 8 * k ≤ m) :
    let L := m / (4 * k)
    1 ≤ L ∧ m ≤ 8 * k * L := by
  have hp : 0 < 4 * k := by omega
  have hL : 1 ≤ m / (4 * k) := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  refine ⟨hL, ?_⟩
  have hu := Nat.le_mul_of_pos_right (4 * k) hL
  have hs := Nat.div_add_mod m (4 * k)
  have hr := Nat.mod_lt m hp
  rw [Nat.mul_assoc] at hs hu ⊢
  omega

/-- The offsets before h are fixed. The later offsets record independent
choices in disjoint blocks, leaving a gap of at least L between blocks. -/
def offsetValue (h : ℕ) (u : Fin (n - h) → Fin L) (a : Fin n) : ℕ :=
  if ha : a.val < h then a.val + 1
  else 2 * (a.val + 1) * L + (u ⟨a.val - h, by omega⟩).val

theorem offsetValue_small (h : ℕ) (u : Fin (n - h) → Fin L) {a : Fin n} (ha : a.val < h) :
    offsetValue h u a = a.val + 1 := by
  rw [offsetValue, dite_eq_left ha]

theorem offsetValue_large (h : ℕ) (u : Fin (n - h) → Fin L) {a : Fin n} (ha : h ≤ a.val) :
    offsetValue h u a = 2 * (a.val + 1) * L + (u ⟨a.val - h, by omega⟩).val := by
  rw [offsetValue, dite_eq_right (not_lt.mpr ha)]

theorem offsetValue_bounds (h : ℕ) (u : Fin (n - h) → Fin L) (hL : 1 ≤ L) (a : Fin n) :
    1 ≤ offsetValue h u a ∧ offsetValue h u a < (2 * (a.val + 1) + 1) * L := by
  by_cases ha : a.val < h
  · rw [offsetValue_small h u ha]
    have := Nat.le_mul_of_pos_right (2 * (a.val + 1) + 1) hL
    omega
  · rw [offsetValue_large h u (le_of_not_gt ha), Nat.add_mul, Nat.one_mul]
    have := Nat.le_mul_of_pos_right (2 * (a.val + 1)) hL
    omega

/-- All earlier offsets are at distance at least L from a variable offset. -/
theorem offsetValue_gap (h : ℕ) (u : Fin (n - h) → Fin L) (hL : 1 ≤ L)
    {a b : Fin n} (hab : a < b) (hb : h ≤ b.val) :
    offsetValue h u a + L ≤ offsetValue h u b := by
  have hu := (offsetValue_bounds h u hL a).2
  have hl := Nat.mul_le_mul_right L (show 2 * (a.val + 1) + 1 + 1 ≤ 2 * (b.val + 1) by omega)
  rw [Nat.add_mul _ 1, Nat.one_mul] at hl
  rw [offsetValue_large h u hb]
  omega

theorem offsetValue_strictMono (h : ℕ) (u : Fin (n - h) → Fin L) (hL : 1 ≤ L) :
    StrictMono (offsetValue h u) := by
  intro a b hab
  by_cases hb : b.val < h
  · rw [offsetValue_small h u hb, offsetValue_small h u (show a.val < h by omega)]
    omega
  · have := offsetValue_gap h u hL hab (le_of_not_gt hb)
    omega

/-- The ordered offsets recover every parameter by reading its own block. -/
theorem offsetValue_injective (h : ℕ) :
    Function.Injective (fun u : Fin (n - h) → Fin L => offsetValue h u (n := n)) := by
  intro u v he
  funext i
  let a : Fin n := ⟨i.val + h, by omega⟩
  have ha : h ≤ a.val := by simp [a]
  have e : offsetValue h u a = offsetValue h v a := congrFun he a
  rw [offsetValue_large h u ha, offsetValue_large h v ha, Nat.add_left_cancel_iff] at e
  have hi : (⟨a.val - h, by omega⟩ : Fin (n - h)) = i := by ext; simp [a]
  rw [hi] at e
  exact Fin.ext e

theorem offsetValue_le (h : ℕ) (u : Fin (n - h) → Fin L) (hL : 1 ≤ L)
    (hn : n < k) (a : Fin n) : offsetValue h u a ≤ 2 * k * L :=
  (offsetValue_bounds h u hL a).2.le.trans (Nat.mul_le_mul_right L (by omega))

/-- The separation is uniformly proportional to the larger offset. -/
theorem offsetValue_relative_gap (h : ℕ) (u : Fin (n - h) → Fin L) (hL : 1 ≤ L)
    (hn : n < k) {a b : Fin n} (hab : a < b) :
    offsetValue h u b ≤ 2 * k * (offsetValue h u b - offsetValue h u a) := by
  by_cases hb : b.val < h
  · have hlt := offsetValue_strictMono h u hL hab
    have hp : 0 < offsetValue h u b - offsetValue h u a := by omega
    refine le_trans ?_ (Nat.le_mul_of_pos_right (2 * k) hp)
    rw [offsetValue_small h u hb]
    omega
  · have := offsetValue_gap h u hL hab (le_of_not_gt hb)
    exact (offsetValue_le h u hL hn b).trans (Nat.mul_le_mul_left _ (by omega))

/-- Adding a common distinguished element to different sorted lists preserves
injectivity, since a finite set uniquely determines its increasing enumeration. -/
theorem exists_powersetCard_insert_of_strictMono {α ι : Type*} [LinearOrder α]
    (hn : n + 1 = k) (i : α) (t : ι → (Fin n ↪ α)) (ht : ∀ u, StrictMono (t u))
    (hinj : Function.Injective (fun u => (t u : Fin n → α)))
    (hne : ∀ u a, t u a ≠ i) :
    ∃ T : ι → Set.powersetCard α k, Function.Injective T ∧
      ∀ u, i ∈ (T u).val ∧ (T u).val.erase i = Finset.univ.map (t u) := by
  have hnmem (u : ι) : i ∉ Finset.univ.map (t u) := by
    intro hi
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
    exact hne u a ha
  have hc (u : ι) : (Finset.univ.map (t u)).card = n := by simp
  let T (u : ι) : Set.powersetCard α k := ⟨insert i (Finset.univ.map (t u)), by
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem (hnmem u), hc, hn]⟩
  have he (u : ι) : (T u).val.erase i = Finset.univ.map (t u) := Finset.erase_insert (hnmem u)
  refine ⟨T, ?_, fun u => ⟨Finset.mem_insert_self _ _, he u⟩⟩
  intro u v huv
  have hmap : Finset.univ.map (t u) = Finset.univ.map (t v) := by rw [← he, ← he, huv]
  have hmem (w : ι) (a : Fin n) : t w a ∈ Finset.univ.map (t w) :=
    Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩
  apply hinj
  exact (Finset.orderEmbOfFin_unique (hc u) (hmem u) (ht u)).trans
    (Finset.orderEmbOfFin_unique (hc u) (fun a => hmap.symm ▸ hmem v a) (ht v)).symm

/-- A family of distinct k-subsets of the first half of the labels. Every
subset contains zero and h small offsets, with the other offsets at least L.
All nonzero offsets satisfy the same relative separation estimate. -/
theorem exists_offsetFamily [NeZero m] (hk : 2 ≤ k) (hm : 8 * k ≤ m) :
    let n := k - 1
    let h := n / 2
    let L := m / (4 * k)
    1 ≤ L ∧ m ≤ 8 * k * L ∧
    ∃ (t : (Fin (n - h) → Fin L) → (Fin n ↪ Fin m))
      (T : (Fin (n - h) → Fin L) → Set.powersetCard (Fin m) k),
      Function.Injective T ∧ ∀ u,
        0 ∈ (T u).val ∧ (T u).val.erase 0 = Finset.univ.map (t u) ∧
        StrictMono (t u) ∧ (∀ a, 1 ≤ (t u a).val ∧ (t u a).val ≤ m / 2) ∧
        (∀ a b, a < b → (t u b).val ≤ 2 * k * ((t u b).val - (t u a).val)) ∧
        (∀ a, a.val < h → (t u a).val ≤ k) ∧ (∀ a, h ≤ a.val → L ≤ (t u a).val) := by
  let n := k - 1
  let h := n / 2
  let L := m / (4 * k)
  let U := Fin (n - h) → Fin L
  obtain ⟨hL, hM⟩ := offsetFamily_scale hk hm
  have hn : n < k := by unfold n; omega
  have hhalf : 2 * k * L ≤ m / 2 := by
    have hb : 4 * k * L ≤ m := Nat.mul_div_le _ _
    rw [Nat.mul_assoc] at hb ⊢
    omega
  have hlo (u : U) (a : Fin n) : 1 ≤ offsetValue h u a := (offsetValue_bounds h u hL a).1
  have hhi (u : U) (a : Fin n) : offsetValue h u a ≤ m / 2 :=
    (offsetValue_le h u hL hn a).trans hhalf
  let t (u : U) : Fin n ↪ Fin m :=
    ⟨fun a => ⟨offsetValue h u a, lt_of_le_of_lt (hhi u a) (by omega)⟩,
      fun _ _ he => (offsetValue_strictMono h u hL).injective (congrArg Fin.val he)⟩
  have ht (u : U) : StrictMono (t u) := fun _ _ hab => offsetValue_strictMono h u hL hab
  have hinj : Function.Injective (fun u => (t u : Fin n → Fin m)) := by
    intro u v he
    apply offsetValue_injective (n := n) h
    exact funext fun a => congrArg Fin.val (congrFun he a)
  have hne (u : U) (a : Fin n) : t u a ≠ 0 := by
    intro he
    exact (Nat.ne_of_gt (hlo u a)) (congrArg Fin.val he)
  obtain ⟨T, hT, hsub⟩ := exists_powersetCard_insert_of_strictMono
    (show n + 1 = k by unfold n; omega) 0 t ht hinj hne
  refine ⟨hL, hM, t, T, hT, fun u => ⟨(hsub u).1, (hsub u).2, ht u,
    fun a => ⟨hlo u a, hhi u a⟩, fun _ _ hab => offsetValue_relative_gap h u hL hn hab, ?_, ?_⟩⟩
  · intro a ha
    change offsetValue h u a ≤ k
    rw [offsetValue_small h u ha]
    omega
  · intro a ha
    change L ≤ offsetValue h u a
    rw [offsetValue_large h u ha]
    exact (Nat.le_mul_of_pos_left L (show 0 < 2 * (a.val + 1) by omega)).trans
      (Nat.le_add_right _ _)

end RSFBase

import Artifact.Support.LinearAlgebra.AdditiveCompound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Set.Card

/-! # Entries and row support of additive compounds -/

noncomputable section
namespace RSFBase
open Set Polynomial

variable {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R] {k : ℕ}

/-- Each deleted element and each new element uniquely determine a neighbor. -/
theorem ncard_neighbors (s : powersetCard I k) :
    {t : powersetCard I k | ∃ i ∈ s.val, ∃ j ∉ s.val,
      t.val = insert j (s.val.erase i)}.ncard = k * (Fintype.card I - k) := by
  let D := ↥s.val × ↥(s.valᶜ)
  let f : D → powersetCard I k := fun p =>
    ⟨insert p.2.val (s.val.erase p.1.val), by
      change (insert _ _ : Finset I).card = k
      rw [Finset.card_insert_of_notMem
        (fun h => (Finset.mem_compl.mp p.2.property) (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem p.1.property,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, p.1.property⟩)]
      exact s.property⟩
  have hdel (p : D) : s.val \ (f p).val = {p.1.val} := by
    change s.val \ insert p.2.val (s.val.erase p.1.val) = _
    rw [Finset.sdiff_insert_of_notMem (Finset.mem_compl.mp p.2.property),
      Finset.sdiff_erase p.1.property, Finset.sdiff_self]
    rfl
  have hf : Function.Injective f := by
    intro p q h
    apply Prod.ext
    · apply Subtype.ext
      exact Finset.singleton_injective ((hdel p).symm.trans (by rw [h, hdel]))
    · apply Subtype.ext
      have hp : p.2.val ∈ (f q).val := h ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp hp).resolve_right fun hx =>
        (Finset.mem_compl.mp p.2.property) (Finset.mem_erase.mp hx).2
  have hr : {t : powersetCard I k | ∃ i ∈ s.val, ∃ j ∉ s.val,
      t.val = insert j (s.val.erase i)} = Set.range f := by
    ext t
    constructor
    · rintro ⟨i, hi, j, hj, h⟩
      exact ⟨(⟨i, hi⟩, ⟨j, Finset.mem_compl.mpr hj⟩), Subtype.ext h.symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, p.1.property, _, Finset.mem_compl.mp p.2.property, rfl⟩
  rw [hr, Set.ncard_range_of_injective hf]
  have hs : s.val.card = k := s.property
  simp [D, Nat.card_eq_fintype_card, Fintype.card_prod, hs]

private abbrev label (s : powersetCard I k) : Fin k ↪o I :=
  powersetCard.ofFinEmbEquiv.symm s

section
omit [Fintype I]
private theorem label_range (s : powersetCard I k) :
    Finset.univ.map (label s).toEmbedding = s.val :=
  congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply s)

private theorem label_count (s : powersetCard I k) (a : Fin k) :
    (s.val.filter (· < label s a)).card = a.val := by
  have h : s.val.filter (· < label s a) = (Finset.Iio a).map (label s).toEmbedding := by
    rw [← label_range s, Finset.filter_map]
    congr 1
    ext b
    simp
  rw [h, Finset.card_map, Fin.card_Iio]

end

/-- The diagonal entries are sums of the selected diagonal coefficients. -/
theorem additiveCompound_diag (A : Matrix I I R) (s : powersetCard I k) :
    additiveCompound k A s s = ∑ i ∈ s.val, A i i := by
  rw [additiveCompound_entry, compound_entry]
  simp only [Matrix.submatrix_add, Pi.add_apply, Matrix.submatrix_smul,
    Pi.smul_apply, Matrix.submatrix_map, Matrix.submatrix_one _ (label s).injective,
    Matrix.coeff_det_one_add_X_smul_one, Matrix.trace]
  conv_rhs => rw [← label_range s, Finset.sum_map]
  rfl

section
omit [Fintype I]

private theorem identity_det (f g : Fin k ↪o I) :
    ((1 : Matrix I I R).submatrix f g).det =
      if (powersetCard.ofFinEmbEquiv f).val = (powersetCard.ofFinEmbEquiv g).val then 1 else 0 := by
  split
  next h =>
    have he : f = g := powersetCard.ofFinEmbEquiv.injective (Subtype.ext h)
    rw [he, Matrix.submatrix_one _ g.injective, Matrix.det_one]
  next h =>
    obtain ⟨x, hx, hx'⟩ := (powersetCard.exists_mem_notMem_iff_ne
      (powersetCard.ofFinEmbEquiv f) (powersetCard.ofFinEmbEquiv g)).mp
        (fun he => h (congrArg Subtype.val he))
    obtain ⟨a, rfl⟩ := (powersetCard.mem_ofFinEmbEquiv_iff_mem_range f x).mp hx
    apply Matrix.det_eq_zero_of_row_eq_zero a
    intro b
    exact Matrix.one_apply_ne (fun e : f a = g b =>
      hx' ((powersetCard.mem_ofFinEmbEquiv_iff_mem_range g _).mpr ⟨b, e.symm⟩))

private abbrev dropLabel (s : powersetCard I (k + 1)) (r : Fin (k + 1)) : Fin k ↪o I :=
  r.succAboveOrderEmb.trans (label s)

private theorem dropLabel_val (s : powersetCard I (k + 1)) (r : Fin (k + 1)) :
    (powersetCard.ofFinEmbEquiv (dropLabel s r)).val = s.val.erase (label s r) := by
  ext x
  rw [Finset.mem_erase]
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := (powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).mp h
    exact ⟨(label s).injective.ne (Fin.succAbove_ne r a),
      (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨r.succAbove a, rfl⟩⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mpr hx'
    have hb : b ∈ Set.range r.succAbove := by
      rw [Fin.range_succAbove]
      exact fun h : b = r => hx (congrArg (label s) h)
    obtain ⟨a, rfl⟩ := hb
    exact (powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).mpr ⟨a, rfl⟩

private theorem coeff_minor_zero (A : Matrix I I R) (f g : Fin k ↪o I) :
    (((1 + (X : R[X]) • A.map C).submatrix f g).det).coeff 0 =
      if (powersetCard.ofFinEmbEquiv f).val = (powersetCard.ofFinEmbEquiv g).val then 1 else 0 := by
  rw [← Matrix.map_one (n := I) (C : R →+* R[X]) C_0 C_1]
  simp only [Matrix.submatrix_add, Pi.add_apply, Matrix.submatrix_smul,
    Pi.smul_apply, Matrix.submatrix_map]
  rw [add_comm, coeff_det_X_add_C_zero, identity_det]

private theorem coeff_laplace (a : R) (p : ℕ) (P : R[X]) :
    ((-1 : R[X]) ^ p * (X * C a) * P).coeff 1 =
      (-1 : R) ^ p * a * P.coeff 0 := by
  have he : (-1 : R[X]) ^ p * (X * C a) * P =
      X * (C ((-1 : R) ^ p * a) * P) := by
    rw [map_mul, map_pow, map_neg, map_one]
    ac_rfl
  rw [he, coeff_X_mul _ 0, coeff_C_mul]

end

private theorem entry_missing_row (A : Matrix I I R) (s t : powersetCard I (k + 1))
    (r : Fin (k + 1)) (hr : label s r ∉ t.val) :
    additiveCompound (k + 1) A s t =
      ∑ c : Fin (k + 1), (-1 : R) ^ (r.val + c.val) * A (label s r) (label t c) *
        (if s.val.erase (label s r) = t.val.erase (label t c) then 1 else 0) := by
  rw [additiveCompound_entry, compound_entry, Matrix.det_succ_row _ r, finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : label s r ≠ label t c := fun h =>
    hr ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨c, h.symm⟩)
  rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply_ne he, zero_add,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, coeff_laplace,
    Matrix.submatrix_submatrix]
  change _ * (((1 + (X : R[X]) • A.map C).submatrix
    (dropLabel s r) (dropLabel t c)).det.coeff 0) = _
  rw [coeff_minor_zero, dropLabel_val, dropLabel_val]

/-- Off-diagonal coefficients are signed single replacements.
The exponents are the zero-based positions in the two increasing enumerations. -/
theorem additiveCompound_offDiag (A : Matrix I I R) (s t : powersetCard I k)
    {i j : I} (hi : i ∈ s.val) (hit : i ∉ t.val) (hj : j ∈ t.val) (hjs : j ∉ s.val) :
    additiveCompound k A s t =
      if s.val.erase i = t.val.erase j then
        (-1 : R) ^ ((s.val.filter (· < i)).card + (t.val.filter (· < j)).card) * A i j
      else 0 := by
  cases k with
  | zero =>
    have h : s.val.card = 0 := s.property
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, hi⟩) h).elim
  | succ k =>
    obtain ⟨r, rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mpr hi
    obtain ⟨c, rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mpr hj
    rw [entry_missing_row A s t r hit, Finset.sum_eq_single c]
    · rw [label_count s r, label_count t c]
      split <;> simp_all [label]
    · intro b _ hbc
      have hne : s.val.erase (label s r) ≠ t.val.erase (label t b) := by
        intro h
        have hm : label t c ∈ s.val.erase (label s r) := by
          rw [h]
          exact Finset.mem_erase.mpr ⟨(label t).injective.ne hbc.symm, hj⟩
        exact hjs (Finset.mem_erase.mp hm).2
      simp [hne]
    · exact fun h => (h (Finset.mem_univ c)).elim

/-- A neighboring entry, with its cofactor sign. -/
theorem additiveCompound_neighbor (A : Matrix I I R) (s t : powersetCard I k)
    {i j : I} (hi : i ∈ s.val) (hj : j ∉ s.val) (ht : t.val = insert j (s.val.erase i)) :
    additiveCompound k A s t =
      (-1 : R) ^ ((s.val.filter (· < i)).card + (t.val.filter (· < j)).card) * A i j := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hit : i ∉ t.val := by simp [ht, hij]
  have hjt : j ∈ t.val := ht.symm ▸ Finset.mem_insert_self _ _
  have he : t.val.erase j = s.val.erase i := by
    rw [ht, Finset.erase_insert (fun h => hj (Finset.mem_erase.mp h).2)]
  rw [additiveCompound_offDiag A s t hi hit hjt hj]
  simp [he]

/-- A nonzero entry is diagonal or differs by a single replacement. -/
theorem additiveCompound_support (A : Matrix I I R) (s t : powersetCard I k)
    (hne : additiveCompound k A s t ≠ 0) :
    s = t ∨ ∃ i ∈ s.val, ∃ j ∉ s.val, t.val = insert j (s.val.erase i) := by
  by_cases h : s = t
  · exact Or.inl h
  obtain ⟨i, hi, hit⟩ := (powersetCard.exists_mem_notMem_iff_ne s t).mp h
  obtain ⟨j, hj, hjs⟩ := (powersetCard.exists_mem_notMem_iff_ne t s).mp (Ne.symm h)
  refine Or.inr ⟨i, hi, j, hjs, ?_⟩
  rw [additiveCompound_offDiag A s t hi hit hj hjs] at hne
  have he : s.val.erase i = t.val.erase j := by
    by_contra h'
    simp [h'] at hne
  rw [he, Finset.insert_erase hj]

/-- At most k(m−k) off-diagonal entries in any row can be nonzero. -/
theorem additiveCompound_row_ncard (A : Matrix I I R) (s : powersetCard I k) :
    {t : powersetCard I k | s ≠ t ∧ additiveCompound k A s t ≠ 0}.ncard ≤
      k * (Fintype.card I - k) := by
  rw [← ncard_neighbors s]
  exact Set.ncard_le_ncard fun t ht => (additiveCompound_support A s t ht.2).resolve_left ht.1

/-- The diagonal contributes at most one additional nonzero element. -/
theorem additiveCompound_row_ncard_le_succ (A : Matrix I I R) (s : powersetCard I k) :
    {t : powersetCard I k | additiveCompound k A s t ≠ 0}.ncard ≤
      k * (Fintype.card I - k) + 1 := by
  rw [← ncard_neighbors s]
  refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_insert_le s _)
  intro t ht
  exact (additiveCompound_support A s t ht).imp_left Eq.symm

/-- In the third additive compound the off-diagonal bound is 3(m−3). -/
theorem additiveCompound_three_row_ncard {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (s : powersetCard (Fin m) 3) :
    {t : powersetCard (Fin m) 3 | s ≠ t ∧ additiveCompound 3 A s t ≠ 0}.ncard ≤
      3 * (m - 3) := by
  simpa using additiveCompound_row_ncard A s

end RSFBase

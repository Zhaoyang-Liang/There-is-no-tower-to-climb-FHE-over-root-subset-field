import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-! # Orbits of the setwise stabilizer of a finite subset -/

namespace RSFBase

open Equiv MulAction
open scoped Pointwise

variable {ι : Type*} [DecidableEq ι]

/-- A permutation carrying one finite subset to another of the same size. -/
private theorem exists_subset_perm (U V : Finset ι) (h : U.card = V.card) :
    ∃ π : Perm ι, ∀ i, π i ∈ V ↔ i ∈ U := by
  let _ : IsPretransitive (Perm ι) (Set.powersetCard ι U.card) :=
    Set.powersetCard.isPretransitive
  obtain ⟨π, hπ⟩ := exists_smul_eq (Perm ι)
    (⟨U, rfl⟩ : Set.powersetCard ι U.card) ⟨V, h.symm⟩
  have hs : π • U = V := congrArg Subtype.val hπ
  exact ⟨π, fun i => hs ▸ Finset.smul_mem_smul_finset_iff π (s := U) (b := i)⟩

/-- Membership in the orbit of U depends only on cardinality and the number of
entries in the marked block T. No finiteness assumption on the ambient set is needed. -/
theorem mem_stabilizer_orbit_iff (T U V : Finset ι) :
    V ∈ orbit (stabilizer (Perm ι) (T : Set ι)) U ↔
      U.card = V.card ∧ (U ∩ T).card = (V ∩ T).card := by
  constructor
  · rintro ⟨π, rfl⟩
    change U.card = (π.val • U).card ∧ (U ∩ T).card = (π.val • U ∩ T).card
    have ht : π.val • T = T := by
      rw [← Finset.coe_injective.eq_iff, Finset.coe_smul_finset]
      exact mem_stabilizer_iff.mp π.property
    refine ⟨(Finset.card_smul_finset _ _).symm, ?_⟩
    simpa only [Finset.smul_finset_inter, ht] using
      (Finset.card_smul_finset π.val (U ∩ T)).symm
  · rintro ⟨hc, hi⟩
    obtain ⟨p, hp⟩ := exists_subset_perm (U.subtype (· ∈ T)) (V.subtype (· ∈ T))
      (by simpa only [Finset.card_subtype, Finset.filter_mem_eq_inter] using! hi)
    have ho : (U \ T).card = (V \ T).card := by
      rw [Finset.card_sdiff, Finset.card_sdiff, hc, Finset.inter_comm T U,
        Finset.inter_comm T V, hi]
    obtain ⟨q, hq⟩ := exists_subset_perm (U.subtype (· ∉ T)) (V.subtype (· ∉ T))
      (by simpa only [Finset.card_subtype, ← Finset.sdiff_eq_filter] using! ho)
    let π := p.subtypeCongr q
    have ht : π ∈ stabilizer (Perm ι) (T : Set ι) := by
      rw [mem_stabilizer_iff]
      ext x
      obtain ⟨i, rfl⟩ := π.surjective x
      rw [← Perm.smul_def, Set.smul_mem_smul_set_iff, Perm.smul_def]
      change i ∈ T ↔ π i ∈ T
      by_cases h : i ∈ T
      · rw [show π i = (p ⟨i, h⟩).val from Perm.subtypeCongr.left_apply p q h]
        exact iff_of_true h (p _).property
      · rw [show π i = (q ⟨i, h⟩).val from Perm.subtypeCongr.right_apply p q h]
        exact iff_of_false h (q _).property
    refine ⟨⟨π, ht⟩, ?_⟩
    change π • U = V
    ext x
    obtain ⟨i, rfl⟩ := π.surjective x
    rw [← Perm.smul_def, Finset.smul_mem_smul_finset_iff, Perm.smul_def]
    by_cases h : i ∈ T
    · rw [show π i = (p ⟨i, h⟩).val from Perm.subtypeCongr.left_apply p q h]
      simpa only [Finset.mem_subtype] using (hp ⟨i, h⟩).symm
    · rw [show π i = (q ⟨i, h⟩).val from Perm.subtypeCongr.right_apply p q h]
      simpa only [Finset.mem_subtype] using (hq ⟨i, h⟩).symm

/-- The orbit is determined by independent choices inside and outside T.
The set U need not have the same cardinality as T. -/
theorem stabilizer_orbit_card_inter [Finite ι] (T U : Finset ι) :
    (orbit (stabilizer (Perm ι) (T : Set ι)) U).ncard =
      T.card.choose (U ∩ T).card * (Nat.card ι - T.card).choose (U \ T).card := by
  let _ := Fintype.ofFinite ι
  let A := T.powersetCard (U ∩ T).card
  let B := Tᶜ.powersetCard (U \ T).card
  let O := orbit (stabilizer (Perm ι) (T : Set ι)) U
  let f : O → (↥A × ↥B) := fun V => by
    have h := (mem_stabilizer_orbit_iff T U V.val).mp V.property
    have hV := h.1
    have hj := h.2
    have ho : (V.val \ T).card = (U \ T).card := by
      have := Finset.card_sdiff_add_card_inter V.val T
      have := Finset.card_sdiff_add_card_inter U T
      omega
    exact (⟨V.val ∩ T, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hj.symm⟩⟩,
      ⟨V.val \ T, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_compl_iff_disjoint_right.mpr Finset.sdiff_disjoint, ho⟩⟩)
  have inj : Function.Injective f := by
    intro V W h
    have hi : V.val ∩ T = W.val ∩ T := congrArg (fun x => x.1.val) h
    have ho : V.val \ T = W.val \ T := congrArg (fun x => x.2.val) h
    exact Subtype.ext ((Finset.sdiff_union_inter V.val T).symm.trans
      ((congrArg₂ (· ∪ ·) ho hi).trans (Finset.sdiff_union_inter W.val T)))
  have surj : Function.Surjective f := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨ha, hca⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨hb, hcb⟩ := Finset.mem_powersetCard.mp hb
    have hd := Finset.subset_compl_iff_disjoint_right.mp hb
    have hi : (b ∪ a) ∩ T = a := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd,
        Finset.inter_eq_left.mpr ha, Finset.empty_union]
    have ho : (b ∪ a) \ T = b := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hx => h.2 (ha hx)),
        fun h => ⟨Or.inl h, Finset.disjoint_left.mp hd h⟩⟩
    have hm : b ∪ a ∈ O := by
      unfold O
      rw [mem_stabilizer_orbit_iff, hi,
        Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right ha hd), hca, hcb,
        Finset.card_sdiff_add_card_inter]
      exact ⟨rfl, rfl⟩
    exact ⟨⟨b ∪ a, hm⟩, Prod.ext (Subtype.ext hi) (Subtype.ext ho)⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩), Nat.card_prod]
  simp only [A, B, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_compl]

/-- Equal-size subsets at replacement distance u give an orbit of size
choose(k,u) times choose(m-k,u). -/
theorem stabilizer_orbit_card [Finite ι] (T U : Finset ι) (hc : T.card = U.card) :
    (orbit (stabilizer (Perm ι) (T : Set ι)) U).ncard =
      T.card.choose (T \ U).card * (Nat.card ι - T.card).choose (T \ U).card := by
  have he : T.card = (U ∩ T).card + (T \ U).card := by
    rw [Finset.inter_comm, add_comm, Finset.card_sdiff_add_card_inter]
  rw [stabilizer_orbit_card_inter, Nat.choose_symm_of_eq_add he,
    ← Finset.card_sdiff_comm hc]

end RSFBase

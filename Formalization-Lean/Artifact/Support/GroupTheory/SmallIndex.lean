import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Small-index subgroups and alternating groups

Acting on the cosets of a proper subgroup embeds a finite simple group
into the symmetric group of the coset space.
-/

namespace RSFBase

/-- A proper subgroup of a simple group has index large enough for the
permutation group of the coset space to contain that group. -/
theorem subgroup_eq_top_of_index_factorial_lt_card {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (B : Subgroup G) (h : B.index.factorial < Nat.card G) : B = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal B.normalCore inferInstance with hbot | htop
  · rw [Subgroup.normalCore_eq_ker] at hbot
    have hinj := (MonoidHom.ker_eq_bot_iff _).mp hbot
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_perm, ← Subgroup.index_eq_card] at hle
    exact (h.not_ge hle).elim
  · exact top_unique (htop ▸ B.normalCore_le)

/-- If `G` contains the alternating group on at least five letters, intersecting
it with `H` at relative index smaller than the number of letters preserves that
alternating group. No containment assumption on `H` is required. -/
theorem alternatingGroup_le_of_relIndex_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 5 ≤ Nat.card ι) {G H : Subgroup (Equiv.Perm ι)}
    (hA : alternatingGroup ι ≤ G) (h : H.relIndex G < Nat.card ι) :
    alternatingGroup ι ≤ H := by
  have : Nontrivial ι := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have := alternatingGroup.isSimpleGroup hm
  let B := H.subgroupOf (alternatingGroup ι)
  have hne : H.relIndex G ≠ 0 := by
    change (H.subgroupOf G).index ≠ 0
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos.ne'
  have hi : B.index < Nat.card ι :=
    lt_of_le_of_lt (Subgroup.relIndex_le_of_le_right hA hne) h
  apply Subgroup.subgroupOf_eq_top.mp
  apply subgroup_eq_top_of_index_factorial_lt_card
  have hfac := Nat.factorial_le (show B.index ≤ Nat.card ι - 1 by omega)
  have hstrict : 2 * (Nat.card ι - 1).factorial < 2 * Nat.card (alternatingGroup ι) := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm]
    have hstep := Nat.factorial_succ (Nat.card ι - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ Nat.card ι by omega)] at hstep
    rw [hstep]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
  exact lt_of_le_of_lt hfac (by omega)

end RSFBase

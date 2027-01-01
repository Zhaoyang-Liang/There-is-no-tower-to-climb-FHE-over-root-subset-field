import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # A transform root for each admissible length over a prime field -/

namespace RSFBase

theorem exists_primitiveRoot_zmod {p n : ℕ} [hp : Fact p.Prime] (h : n ∣ p - 1) :
    ∃ ζ : ZMod p, IsPrimitiveRoot ζ n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hg' : IsPrimitiveRoot (g : ZMod p) (p - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  obtain ⟨a, ha⟩ := h
  rw [Nat.mul_comm] at ha
  exact ⟨_, hg'.pow (Nat.sub_pos_of_lt hp.out.one_lt) ha⟩

end RSFBase

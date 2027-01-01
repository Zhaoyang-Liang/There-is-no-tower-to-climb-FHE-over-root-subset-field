import Artifact.Support.Combinatorics.GridPacking
import Artifact.Support.LinearAlgebra.AxisStages

/-! # Size of intermediate grids in the exterior-power factorization -/

namespace RSFBase
open Set

variable {m k a b : ℕ}

/-- Even disjoint row and column selections already give one state for every
k-subset and each of its a-element subsets. The full grid also permits
overlap. -/
theorem choose_lt_axisState_count (hk : k ≤ m) (ha : 0 < a) (hak : a < k) :
    m.choose k < m.choose a * m.choose (k - a) := by
  have hs : 1 < k.choose a := by
    have h := Nat.choose_le_choose a (show a + 1 ≤ k from hak)
    rw [Nat.choose_succ_self_right] at h
    omega
  calc
    m.choose k = m.choose k * 1 := (Nat.mul_one _).symm
    _ < m.choose k * k.choose a := Nat.mul_lt_mul_of_pos_left hs (Nat.choose_pos hk)
    _ = m.choose a * (m - a).choose (k - a) := Nat.choose_mul hak.le
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le _ _))

/-- At every interior stage the axis state has more entries than a single
array indexed by k-subsets. -/
theorem axisState_card_gt (hk : k ≤ m) (hab : a + b = k) (ha : 0 < a) (hak : a < k) :
    Nat.card (powersetCard (Fin m) k) <
      Nat.card (powersetCard (Fin m) a × powersetCard (Fin m) b) := by
  rw [axisState_card m k a b hab, powersetCard.card, Nat.card_fin]
  exact choose_lt_axisState_count hk ha hak

/-- The strict inequality holds precisely at the intermediate grids. -/
theorem GridPacking.card_grid_gt_iff (hk : k ≤ m) (hab : a + b = k) :
    Nat.card (powersetCard (Fin m) k) < Nat.card (GridPacking.Grid m a b) ↔
      0 < a ∧ a < k := by
  refine ⟨fun h => ?_, fun h => axisState_card_gt hk hab h.1 h.2⟩
  rw [GridPacking.card_grid, powersetCard.card, Nat.card_fin] at h
  have hn : a ≠ 0 := by
    rintro rfl
    simp [← hab] at h
  have hm : b ≠ 0 := by
    rintro rfl
    simp [← hab] at h
  omega

/-- An injective placement of all states into a single k-subset array is
impossible at an interior stage. -/
theorem GridPacking.no_single_array (hk : k ≤ m) (hab : a + b = k)
    (ha : 0 < a) (hak : a < k) (f : GridPacking.Grid m a b → powersetCard (Fin m) k) :
    ¬ Function.Injective f := fun hf =>
  (axisState_card_gt hk hab ha hak).not_ge (Nat.card_le_card_of_injective f hf)

end RSFBase

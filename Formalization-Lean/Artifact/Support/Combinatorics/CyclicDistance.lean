import Mathlib.Data.Nat.Dist

/-! # Shortest distance between two labels on a cycle -/

namespace RSFBase
variable {m : ℕ}

/-- The smaller of the two lengths between i and j on an m-cycle. -/
def cyclicDistance (i j : Fin m) : ℕ :=
  min (Nat.dist i.val j.val) (m - Nat.dist i.val j.val)

theorem cyclicDistance_comm (i j : Fin m) :
    cyclicDistance i j = cyclicDistance j i := by
  simp only [cyclicDistance, Nat.dist_comm i.val j.val]

@[simp]
theorem cyclicDistance_self (i : Fin m) : cyclicDistance i i = 0 := by
  simp [cyclicDistance]

@[simp]
theorem cyclicDistance_eq_zero_iff {i j : Fin m} : cyclicDistance i j = 0 ↔ i = j := by
  unfold cyclicDistance Nat.dist
  omega

theorem cyclicDistance_pos_iff {i j : Fin m} : 0 < cyclicDistance i j ↔ i ≠ j :=
  Nat.pos_iff_ne_zero.trans (not_congr cyclicDistance_eq_zero_iff)

theorem cyclicDistance_pos {i j : Fin m} (hij : i ≠ j) : 0 < cyclicDistance i j :=
  cyclicDistance_pos_iff.mpr hij

theorem cyclicDistance_le_dist (i j : Fin m) :
    cyclicDistance i j ≤ Nat.dist i.val j.val := min_le_left _ _

theorem cyclicDistance_le_half (i j : Fin m) : cyclicDistance i j ≤ m / 2 := by
  unfold cyclicDistance
  omega

theorem cyclicDistance_of_le {i j : Fin m} (hij : i.val ≤ j.val) :
    cyclicDistance i j = min (j.val - i.val) (m - (j.val - i.val)) := by
  rw [cyclicDistance, Nat.dist_eq_sub_of_le hij]

end RSFBase

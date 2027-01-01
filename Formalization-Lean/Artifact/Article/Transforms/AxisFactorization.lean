import Artifact.Support.LinearAlgebra.AxisStages
import Artifact.Support.LinearAlgebra.AxisProduct

/-! # The rectangular layers of the axis factorization -/

namespace RSF
open RSFBase Matrix Set
open scoped Matrix.Norms.L2Operator

variable {m k a b : ℕ}

/-- One step of the actual recursive state, with the two position signs. -/
theorem axis_step (A : Matrix (Fin m) (Fin m) ℂ) (u : powersetCard (Fin m) k → ℂ)
    (a b : ℕ) (h : a + 1 + b = k)
    (S : powersetCard (Fin m) (a + 1)) (H : powersetCard (Fin m) b) :
    axisState A u (a + 1) b h (S,H) =
      (∑ i : ↥S.val, ∑ j : ↥H.valᶜ,
        (-1 : ℂ) ^ (a - axisRank i.val S.val + axisRank j.val H.val) * A i.val j.val *
          axisState A u a (b + 1) (by omega) (axisErase S i, axisInsert H j)) /
        (Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ)) : ℂ) := by
  rw [axisState_succ, axisLayer_mulVec]

/-- The row and column counts and both bounds for the layer from a to a + 1. -/
theorem axis_layer_bounds (A : Matrix (Fin m) (Fin m) ℂ) (a b : ℕ) (h : a + 1 + b = k) :
    Nat.card (powersetCard (Fin m) (a + 1) × powersetCard (Fin m) b) =
        m.choose (a + 1) * m.choose (k - (a + 1)) ∧
    Nat.card (powersetCard (Fin m) a × powersetCard (Fin m) (b + 1)) =
        m.choose a * m.choose (k - a) ∧
    ‖axisLayer a b A‖ ≤ ‖A‖ ∧
    ∀ y, {x | axisLayer a b A y x ≠ 0}.ncard ≤ (a + 1) * (m - k + a + 1) := by
  refine ⟨axisState_card _ _ _ _ h, axisState_card _ _ _ _ (by omega),
    norm_axisLayer_le _ _ _, fun y => (axisLayer_row_ncard _ _ _ y).trans ?_⟩
  exact Nat.mul_le_mul_left _ (by omega)

/-- L14. The layers implement the exterior power exactly, with fixed endpoints,
Euclidean operator norm bounds, and the stated per-row support bound. -/
theorem axis_factorization (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    Matrix.of (fun I T => axisProduct A k k 0 (Nat.add_zero k) (I, axisEmpty m) T) =
        compound k A ∧
    (∀ (u : powersetCard (Fin m) k → ℂ) (T : powersetCard (Fin m) k),
      axisState A u 0 k (Nat.zero_add k) (axisEmpty m, T) = u T ∧
      axisState A u k 0 (Nat.add_zero k) (T, axisEmpty m) = (compound k A *ᵥ u) T) ∧
    ∀ a b : ℕ, a + 1 + b = k →
      ‖axisLayer a b A‖ ≤ ‖A‖ ∧
      ∀ y, {x | axisLayer a b A y x ≠ 0}.ncard ≤ (a + 1) * (m - k + a + 1) := by
  exact ⟨axisProduct_eq_compound A k, fun u T =>
    ⟨axisState_zero A u (axisEmpty m, T), axisState_final A u T⟩,
    fun a b h => (axis_layer_bounds A a b h).2.2⟩

end RSF

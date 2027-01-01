import Artifact.Support.LinearAlgebra.AxisLayerNorm
import Artifact.Support.LinearAlgebra.AxisProduct
import Artifact.Support.LinearAlgebra.OperatorExtension

/-! # Coordinates and norm of every prefix of the rectangular factorization -/

noncomputable section
namespace RSFBase
open Set Matrix
open scoped Matrix.Norms.L2Operator

variable {m k a b : ℕ}

/-- The number of states treats the selected rows and remaining columns independently. -/
theorem axisState_card (m k a b : ℕ) (h : a + b = k) :
    Nat.card (powersetCard (Fin m) a × powersetCard (Fin m) b) =
      m.choose a * m.choose (k - a) := by
  rw [Nat.card_prod, powersetCard.card, powersetCard.card, Nat.card_fin, ← h, Nat.add_sub_cancel_left]

/-- The array after a steps, indexed by the selected rows and remaining columns. -/
def axisState (A : Matrix (Fin m) (Fin m) ℂ) (u : powersetCard (Fin m) k → ℂ)
    (a b : ℕ) (h : a + b = k) :
    powersetCard (Fin m) a × powersetCard (Fin m) b → ℂ :=
  axisProduct A k a b h *ᵥ u

theorem axisState_zero (A : Matrix (Fin m) (Fin m) ℂ) (u : powersetCard (Fin m) k → ℂ)
    (y : powersetCard (Fin m) 0 × powersetCard (Fin m) k) :
    axisState A u 0 k (Nat.zero_add k) y = u y.2 := by
  simp [axisState, Matrix.mulVec, dotProduct, axisProduct_zero, ite_mul]

theorem axisState_succ (A : Matrix (Fin m) (Fin m) ℂ) (u : powersetCard (Fin m) k → ℂ)
    (a b : ℕ) (h : a + 1 + b = k) :
    axisState A u (a + 1) b h = axisLayer a b A *ᵥ axisState A u a (b + 1) (by omega) := by
  rw [axisState, axisProduct_succ, axisState, mulVec_mulVec]

/-- Every prefix satisfies the product estimate, including zero rows or columns. -/
theorem norm_axisProduct_le (A : Matrix (Fin m) (Fin m) ℂ) (k a b : ℕ) (h : a + b = k) :
    ‖axisProduct A k a b h‖ ≤ ‖A‖ ^ a := by
  induction a generalizing b with
  | zero =>
    have hb : b = k := by omega
    subst b
    rw [pow_zero]
    refine (l2_opNorm_le_iff_sum_sq _ zero_le_one).mpr fun u => ?_
    have hc : Fintype.card (powersetCard (Fin m) 0) = 1 := by
      rw [← Nat.card_eq_fintype_card, powersetCard.card, Nat.choose_zero_right]
    change (∑ y, ‖axisState A u 0 k (Nat.zero_add k) y‖ ^ 2) ≤ _
    simp [Fintype.sum_prod_type, axisState_zero, hc]
  | succ a ih =>
    rw [axisProduct_succ, pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (norm_axisLayer_le _ _ _) (ih (b + 1) (by omega))
        (norm_nonneg _) (norm_nonneg _))

/-- Reading the only empty column-set coordinate preserves the upper bound. -/
theorem norm_axisProduct_final_le (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    ‖Matrix.of (fun I T => axisProduct A k k 0 (Nat.add_zero k) (I, axisEmpty m) T)‖ ≤
      ‖A‖ ^ k := by
  exact (norm_submatrix_rows_le (axisProduct A k k 0 (Nat.add_zero k))
    (fun I => (I, axisEmpty m)) (fun _ _ he => congrArg Prod.fst he)).trans
      (norm_axisProduct_le _ _ _ _ _)

/-- Evaluating the last state at the empty column set gives the compound action. -/
theorem axisState_final (A : Matrix (Fin m) (Fin m) ℂ) (u : powersetCard (Fin m) k → ℂ)
    (T : powersetCard (Fin m) k) :
    axisState A u k 0 (Nat.add_zero k) (T, axisEmpty m) = (compound k A *ᵥ u) T := by
  rw [← axisProduct_eq_compound]
  rfl

/-- The kth compound is bounded by the kth power of the Euclidean operator norm. -/
theorem norm_compound_le (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    ‖compound k A‖ ≤ ‖A‖ ^ k := by
  rw [← axisProduct_eq_compound]
  exact norm_axisProduct_final_le A k

end RSFBase

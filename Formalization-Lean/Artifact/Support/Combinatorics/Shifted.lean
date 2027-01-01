import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Fin.Basic

/-! # Weakly increasing tuples and subsets

All indices are zero-based. The sorted columns are obtained by adding the
position to each entry. The empty tuple and the full subset are included.
-/

namespace RSFBase

open Set

variable {k m : ℕ}

/-- A weakly increasing tuple of length k in the closed interval [0, m-k]. -/
abbrev RectTuple (k m : ℕ) := Fin k →o Fin (m - k + 1)

/-- Shifting by the position changes weak inequalities to strict ones. -/
def shiftTuple (h : k ≤ m) (a : RectTuple k m) : Fin k ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i => ⟨(a i).val + i.val, by
    have := (a i).isLt
    omega⟩) (by
      intro i j hij
      have ha := a.monotone hij.le
      change (a i).val + i.val < (a j).val + j.val
      omega)

private theorem sub_position_monotone (f : Fin k ↪o Fin m) :
    Monotone (fun i => (f i).val - i.val) := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := f.strictMono (Fin.castSucc_lt_succ (i := i))
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega

private theorem sub_position_bound (f : Fin k ↪o Fin m) (i : Fin k) :
    (f i).val - i.val ≤ m - k := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h := sub_position_monotone f (Fin.le_last i)
    simp only [Fin.val_last] at h
    have := (f (Fin.last n)).isLt
    omega

private theorem position_le_value (f : Fin k ↪o Fin m) (i : Fin k) :
    i.val ≤ (f i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := f.strictMono (Fin.castSucc_lt_succ (i := i))
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ]
      omega

/-- Recover the weakly increasing tuple by subtracting each position. -/
def unshiftTuple (f : Fin k ↪o Fin m) : RectTuple k m where
  toFun i := ⟨(f i).val - i.val, Nat.lt_succ_of_le (sub_position_bound f i)⟩
  monotone' := fun _ _ h => sub_position_monotone f h

def shiftTupleEquiv (h : k ≤ m) : RectTuple k m ≃ (Fin k ↪o Fin m) where
  toFun := shiftTuple h
  invFun := unshiftTuple
  left_inv a := by
    ext i
    exact Nat.add_sub_cancel (a i).val i.val
  right_inv f := by
    ext i
    exact Nat.sub_add_cancel (position_le_value f i)

/-- Weakly increasing tuples correspond bijectively to k-subsets of Fin m. -/
def tupleSubsetEquiv (h : k ≤ m) : RectTuple k m ≃ powersetCard (Fin m) k :=
  (shiftTupleEquiv h).trans powersetCard.ofFinEmbEquiv

theorem tupleSubsetEquiv_column (h : k ≤ m) (a : RectTuple k m) (i : Fin k) :
    (powersetCard.ofFinEmbEquiv.symm (tupleSubsetEquiv h a) i).val = (a i).val + i.val := by
  rw [tupleSubsetEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem tupleSubsetEquiv_inverse (h : k ≤ m) (s : powersetCard (Fin m) k) (i : Fin k) :
    ((tupleSubsetEquiv h).symm s i).val = (powersetCard.ofFinEmbEquiv.symm s i).val - i.val :=
  rfl

theorem card_rectTuple (h : k ≤ m) : Nat.card (RectTuple k m) = m.choose k := by
  rw [Nat.card_congr (tupleSubsetEquiv h), powersetCard.card, Nat.card_fin]

end RSFBase

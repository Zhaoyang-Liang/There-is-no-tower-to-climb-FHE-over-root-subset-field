import Artifact.Support.LinearAlgebra.GridTrace

/-! # Executing grid passes one line at a time -/

noncomputable section
namespace RSFBase.GridTrace
open Matrix

variable {I A K : Type*} {n k w s : ℕ}

section Rows
variable [DecidableEq I]

/-- Only a view changes here. The row operation has already written the
row back to its destination. -/
def rowStep (f : A → Run A) (i : I) (x : I → A) : Run (I → A) :=
  (f (x i)).view (Function.update x i)

private theorem row_fold (F : A → A) (l : List I) (hl : l.Nodup) (x : I → A) (i : I) :
    l.foldr (fun j y => Function.update y j (F (y j))) x i =
      if i ∈ l then F (x i) else x i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons]
    by_cases he : i = j
    · subst j
      rw [Function.update_self, ih hl.2]
      simp [hl.1]
    · rw [Function.update_of_ne he, ih hl.2]
      simp [he]

/-- Serial overwrites of distinct rows preserve every future input row. -/
def rows [Fintype I] (f : A → Run A) (x : I → A) : Run (I → A) :=
  loop Finset.univ.toList (rowStep f) x

theorem rows_meets [Fintype I] {f : A → Run A} {F : A → A}
    (hf : ∀ y, Meets (f y) (F y) w s) (x : I → A) :
    Meets (rows f x) (fun i => F (x i)) (Nat.card I * w) s := by
  let action := fun i (y : I → A) => Function.update y i (F (y i))
  have hs (i : I) (y : I → A) : Meets (rowStep f i y) (action i y) w s :=
    (hf _).view (Function.update y i)
  have he : (Finset.univ : Finset I).toList.foldr action x = fun i => F (x i) := by
    funext i
    exact (row_fold F _ (Finset.nodup_toList _) x i).trans (ite_eq_left (by simp))
  have h := loop_meets hs Finset.univ.toList x
  rw [he, Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  exact h

end Rows

abbrev LineOp (n : ℕ) (K : Type*) := (Fin n → K) → Run (Fin n → K)
abbrev Grid (k n : ℕ) (K : Type*) := (Fin k → Fin n) → K

/-- One axis is traversed by independent keys. The two coordinate changes
use the same array with an equivalent address type. -/
def runAxis (f : LineOp n K) (a : Fin k) (x : Grid k n K) : Run (Grid k n K) :=
  let e := gridLineEquiv n a
  (rows f (fun v t => x (e.symm (t, v)))).view fun y i => y (e i).2 (e i).1

/-- A line implementation suffices to certify an entire multidimensional
sweep. Its peak space is reused across lines and across axes. -/
def sweep (f : LineOp n K) (x : Grid k n K) : Run (Grid k n K) :=
  loop Finset.univ.toList (runAxis f) x

theorem runAxis_meets {f : LineOp n K} {F : (Fin n → K) → Fin n → K}
    (hf : ∀ y, Meets (f y) (F y) w s) (a : Fin k) (x y : Grid k n K)
    (hy : ∀ v t, y ((gridLineEquiv n a).symm (t, v)) =
      F (fun j => x ((gridLineEquiv n a).symm (j, v))) t) :
    Meets (runAxis f a x) y (n ^ (k - 1) * w) s := by
  let e := gridLineEquiv n a
  let u (v : GridLineKey n a) (t : Fin n) := x (e.symm (t, v))
  let unroll := fun (z : GridLineKey n a → Fin n → K) (i : Fin k → Fin n) =>
    z (e i).2 (e i).1
  have h := (rows_meets hf u).view unroll
  have he : unroll (fun v => F (u v)) = y := by
    funext i
    exact (hy (e i).2 (e i).1).symm.trans
      (congrArg y ((e.symm_apply_apply i)))
  rw [he, gridLineKey_card] at h
  exact h

theorem sweep_meets {f : LineOp n K} {F : (Fin n → K) → Fin n → K}
    (hf : ∀ y, Meets (f y) (F y) w s) (op : Fin k → Grid k n K → Grid k n K)
    (hop : ∀ a x v t, op a x ((gridLineEquiv n a).symm (t, v)) =
      F (fun j => x ((gridLineEquiv n a).symm (j, v))) t) (x : Grid k n K) :
    Meets (sweep f x) (Finset.univ.toList.foldr op x) (Nat.card (GridLines k n) * w) s := by
  have h := loop_meets (fun a y => runAxis_meets hf a y (op a y) (hop a y))
    Finset.univ.toList x
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    ← gridLines_card] at h
  exact h

/-- Copy between an array view and a contiguous line buffer, charging both
the source read and the destination write at every position. -/
def transfer (x : Fin n → K) : Run (Fin n → K) := tabulate (read x)

theorem transfer_meets (x : Fin n → K) : Meets (transfer x) x (2 * n) 0 := by
  have h (i : Fin n) : Meets (read x i) (x i) 1 0 := ⟨rfl, le_rfl, le_rfl⟩
  simpa only [transfer, Nat.card_fin, Nat.mul_comm n, show 1 + 1 = 2 by decide] using tabulate_meets h

/-- One line call, with explicit gather and scatter and two local buffers. -/
def buffered (f : LineOp n K) (x : Fin n → K) : Run (Fin n → K) :=
  ((transfer x).bind fun z => (f z).bind transfer).frame (2 * n)

theorem buffered_meets {f : LineOp n K} {F : (Fin n → K) → Fin n → K}
    (hf : ∀ y, Meets (f y) (F y) w s) (x : Fin n → K) :
    Meets (buffered f x) (F x) (w + 4 * n) (2 * n + s) := by
  have h := (transfer_meets x).bind (f := fun z => (f z).bind transfer)
    ((hf x).bind (f := transfer) (transfer_meets _))
  rw [show 2 * n + (w + 2 * n) = w + 4 * n by omega, max_eq_left (Nat.zero_le _),
    max_eq_right (Nat.zero_le _)] at h
  exact h.frame _

/-- The sole transform assumption is a bound and a value specification
for every vector passed to a length-n kernel. No map on full grids is
assumed as a primitive. -/
theorem transform_meets [CommSemiring K] {f : LineOp n K} (M : Matrix (Fin n) (Fin n) K)
    (hf : ∀ y, Meets (f y) (M *ᵥ y) w s) (x : Grid k n K) :
    Meets (sweep (buffered f) x) (tensorPowerMatrix k M *ᵥ x)
      (Nat.card (GridLines k n) * (w + 4 * n)) (2 * n + s) := by
  rw [tensorPowerMatrix_eq_gridAxisPass]
  exact sweep_meets (buffered_meets hf) (gridAxisPass M) (gridAxisPass_line M) x

end RSFBase.GridTrace

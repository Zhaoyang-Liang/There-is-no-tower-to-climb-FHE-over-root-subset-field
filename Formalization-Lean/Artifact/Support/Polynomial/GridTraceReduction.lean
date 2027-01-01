import Artifact.Support.LinearAlgebra.GridTraceLines
import Artifact.Support.Polynomial.TrinomialSweep

/-! # Counting the in-place trinomial updates -/

noncomputable section
namespace RSFBase.GridTrace
open TrinomialSweep

variable {I A K : Type*} {m n k r w : ℕ}

/-- A loop of constant-work primitives has an exact tally, including
when the list is empty or a vector happens to contain only zeroes. -/
theorem loop_work {f : I → A → Run A} (hf : ∀ i x, (f i x).work = w)
    (l : List I) (x : A) : (loop l f x).work = l.length * w := by
  induction l with
  | nil => simp [loop, done]
  | cons i l ih =>
    change ((loop l f x).bind (f i)).work = _
    simp only [Run.bind, hf, ih, List.length_cons, Nat.succ_mul]

theorem rows_work [DecidableEq I] [Fintype I] {f : A → Run A}
    (hf : ∀ y, (f y).work = w) (x : I → A) :
    (rows f x).work = Nat.card I * w := by
  have he (i : I) (y : I → A) : (rowStep f i y).work = w := hf _
  rw [rows, loop_work he, Finset.length_toList, Finset.card_univ, Nat.card_eq_fintype_card]

theorem runAxis_work {f : LineOp n K} (hf : ∀ y, (f y).work = w)
    (a : Fin k) (x : Grid k n K) :
    (runAxis f a x).work = n ^ (k - 1) * w := by
  simp only [runAxis, Run.view, rows_work hf, gridLineKey_card]

theorem sweep_work {f : LineOp n K} (hf : ∀ y, (f y).work = w) (x : Grid k n K) :
    (sweep f x).work = Nat.card (GridLines k n) * w := by
  rw [sweep, loop_work (runAxis_work hf), Finset.length_toList, Finset.card_univ,
    Fintype.card_fin, gridLines_card, mul_assoc]

variable [CommRing K] (hr : r < m) (hn : m + r ≤ n)

/-- Three scalar registers. The updated upper coefficient overwrites the
upper register, doubling overwrites the source, then subtraction overwrites
the lower register. There are three reads and three writes. -/
def reduceStep (t : Fin r) (x : Fin n → K) : Run (Fin n → K) :=
  ((read x (source hn t)).bind fun c =>
    (read x (upper hr hn t)).bind fun a =>
    (read x (lower hn t)).bind fun b =>
    (add a c).bind fun a' =>
    (add c c).bind fun cc =>
    (sub b cc).bind fun b' =>
    (write x (upper hr hn t) a').bind fun y =>
    (write y (lower hn t) b').bind fun z =>
    write z (source hn t) 0).frame 3

theorem reduceStep_meets (t : Fin r) (x : Fin n → K) :
    Meets (reduceStep hr hn t x) (step hr hn t x) 9 3 := by
  refine ⟨?_, le_rfl, le_rfl⟩
  simp only [reduceStep, Run.bind, Run.frame, read, write, add, sub, step, two_mul]

def reduceLine (x : Fin n → K) : Run (Fin n → K) :=
  loop Finset.univ.toList (reduceStep hr hn) x

theorem reduceLine_meets (x : Fin n → K) :
    Meets (reduceLine hr hn x) (Finset.univ.toList.foldr (step hr hn) x) (r * 9) 3 := by
  have h := loop_meets (reduceStep_meets hr hn) Finset.univ.toList x
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem reduce_meets (x : Grid k n K) :
    Meets (sweep (reduceLine hr hn) x) (TrinomialSweep.reduce hr hn x)
      (Nat.card (GridLines k n) * (r * 9)) 3 :=
  sweep_meets (reduceLine_meets hr hn) (axis hr hn)
    (fun a y v t => congrFun (axis_line hr hn a y v) t) x

theorem reduce_work (x : Grid k n K) :
    (sweep (reduceLine hr hn) x).work = 9 * (k * n ^ (k - 1) * r) := by
  have h (y : Fin n → K) : (reduceLine hr hn y).work = r * 9 := by
    have ht (t : Fin r) (u : Fin n → K) : (reduceStep hr hn t u).work = 9 := rfl
    rw [reduceLine, loop_work ht, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  rw [sweep_work h, gridLines_card]
  ac_rfl

end RSFBase.GridTrace

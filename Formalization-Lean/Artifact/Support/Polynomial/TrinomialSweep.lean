import Artifact.Support.Polynomial.GridReductionPass

/-! # In-place reduction of a line by the relation X^m = X - 2

The high exponents m through m+r−1 are visited once. The inequality r < m
keeps every destination below the first source, in any order of traversal.
-/

noncomputable section
namespace RSFBase.TrinomialSweep
open Matrix Polynomial

variable {m n r : ℕ}
variable {R : Type*} [CommRing R]

def source (hn : m + r ≤ n) (t : Fin r) : Fin n := ⟨m + t.val, by omega⟩
def lower (hn : m + r ≤ n) (t : Fin r) : Fin n := ⟨t.val, by omega⟩
def upper (hr : r < m) (hn : m + r ≤ n) (t : Fin r) : Fin n := ⟨t.val + 1, by omega⟩

variable (hr : r < m) (hn : m + r ≤ n)

theorem source_injective : Function.Injective (source hn) := by
  intro t u h
  simp only [source, Fin.mk.injEq, Nat.add_left_cancel_iff] at h
  exact Fin.ext h

include hr in
theorem source_ne_lower (t u : Fin r) : source hn t ≠ lower hn u := by
  simp only [source, lower, ne_eq, Fin.mk.injEq]
  omega

theorem source_ne_upper (t u : Fin r) : source hn t ≠ upper hr hn u := by
  simp only [source, upper, ne_eq, Fin.mk.injEq]
  omega

theorem lower_ne_upper (t : Fin r) : lower hn t ≠ upper hr hn t := by
  simp only [lower, upper, ne_eq, Fin.mk.injEq]
  omega

/-- A step reads the source and both destinations, performs a doubling,
an addition and a subtraction, and writes the three indicated entries. -/
def step (t : Fin r) (x : Fin n → R) : Fin n → R :=
  Function.update (Function.update (Function.update x (upper hr hn t)
    (x (upper hr hn t) + x (source hn t))) (lower hn t)
    (x (lower hn t) - 2 * x (source hn t))) (source hn t) 0

def delta (t : Fin r) (i : Fin n) : R :=
  (if i = upper hr hn t then 1 else 0) - (if i = lower hn t then 2 else 0) -
    (if i = source hn t then 1 else 0)

theorem step_apply (t : Fin r) (x : Fin n → R) (i : Fin n) :
    step hr hn t x i = x i + delta hr hn t i * x (source hn t) := by
  by_cases hs : i = source hn t
  · subst i
    simp [step, delta, source_ne_lower hr hn, source_ne_upper hr hn]
  by_cases hl : i = lower hn t
  · subst i
    simp [step, delta, hs, lower_ne_upper hr hn, sub_eq_add_neg]
  by_cases hu : i = upper hr hn t
  · subst i
    simp [step, delta, hs, hl]
  simp [step, delta, hs, hl, hu]

theorem fold_source (l : List (Fin r)) (x : Fin n → R) (t : Fin r) (ht : t ∉ l) :
    l.foldr (step hr hn) x (source hn t) = x (source hn t) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at ht
    have hne := (source_injective hn).ne ht.1
    rw [List.foldr_cons, step_apply, ih ht.2]
    simp [delta, source_ne_upper hr hn, source_ne_lower hr hn, hne]

theorem fold_apply (l : List (Fin r)) (hl : l.Nodup) (x : Fin n → R) (i : Fin n) :
    l.foldr (step hr hn) x i =
      x i + ∑ t ∈ l.toFinset, delta hr hn t i * x (source hn t) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, step_apply, fold_source hr hn l x a hl.1, ih hl.2,
      List.toFinset_cons, Finset.sum_insert (by simpa using hl.1)]
    ac_rfl

/-- This matrix specifies the result of the sparse updates. There is no
need to materialize the matrix or use a dense matrix-vector algorithm. -/
def lineMatrix : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (if i = j then 1 else 0) +
    ∑ t : Fin r, if j = source hn t then delta hr hn t i else 0

theorem lineMatrix_mulVec (x : Fin n → R) :
    lineMatrix hr hn *ᵥ x =
      (Finset.univ : Finset (Fin r)).toList.foldr (step hr hn) x := by
  funext i
  rw [fold_apply _ _ _ (Finset.nodup_toList _), Finset.toList_toFinset]
  simp only [Matrix.mulVec, dotProduct, lineMatrix, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    simp

theorem lineMatrix_low (j : Fin n) (hj : j.val < m) (i : Fin n) :
    lineMatrix hr hn (R := R) i j = if i = j then 1 else 0 := by
  have hneq (t : Fin r) : j ≠ source hn t := by
    intro h
    have he : j.val = m + t.val := congrArg Fin.val h
    omega
  simp [lineMatrix, hneq]

theorem lineMatrix_high (t : Fin r) (i : Fin n) :
    lineMatrix hr hn (R := R) i (source hn t) =
      (if i = upper hr hn t then 1 else 0) - (if i = lower hn t then 2 else 0) := by
  simp only [lineMatrix, Matrix.of_apply, (source_injective hn).eq_iff]
  simp [delta]

theorem column_low (j : Fin n) (hj : j.val < m) :
    gridColumnPolynomial (lineMatrix hr hn (R := R)) j = X ^ j.val := by
  simp [gridColumnPolynomial, lineMatrix_low hr hn j hj, apply_ite C]

theorem column_high (t : Fin r) :
    gridColumnPolynomial (lineMatrix hr hn (R := R)) (source hn t) =
      X ^ (t.val + 1) - C 2 * X ^ t.val := by
  simp only [gridColumnPolynomial, lineMatrix_high, map_sub, sub_mul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem (upper hr hn t) (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (lower hn t) (Finset.mem_univ _)]
  · simp [upper, lower]
  · intro i _ hi
    simp [hi]
  · intro i _ hi
    simp [hi]

variable {k : ℕ}

/-- The actual line loop at an individual point. -/
def axis (a : Fin k) (u : (Fin k → Fin n) → R) (x : Fin k → Fin n) : R :=
  (Finset.univ : Finset (Fin r)).toList.foldr (step hr hn)
    (fun j => u (Function.update x a j)) (x a)

theorem axis_eq_gridAxisPass :
    axis hr hn (k := k) (R := R) = gridAxisPass (lineMatrix hr hn) := by
  funext a u x
  rw [axis, ← lineMatrix_mulVec]
  rfl

/-- A single run of the line loop returns the entire output on the given
line, so simultaneous reads from different lines are unnecessary. -/
theorem axis_line (a : Fin k) (u : (Fin k → Fin n) → R) (v : GridLineKey n a) :
    (fun i => axis hr hn a u ((gridLineEquiv n a).symm (i, v))) =
      (Finset.univ : Finset (Fin r)).toList.foldr (step hr hn)
        (fun j => u ((gridLineEquiv n a).symm (j, v))) := by
  funext i
  rw [axis_eq_gridAxisPass, gridAxisPass_line, lineMatrix_mulVec]

/-- One pass on each axis, with r high-power visits on each line. -/
def reduce (u : (Fin k → Fin n) → R) : (Fin k → Fin n) → R :=
  (Finset.univ : Finset (Fin k)).toList.foldr (axis hr hn) u

theorem reduce_eq_gridReduce (f : R[X])
    (hl : ∀ j : ℕ, j < m → X ^ j %ₘ f = X ^ j)
    (hh : ∀ t : ℕ, t < r → X ^ (m + t) %ₘ f = X ^ (t + 1) - C 2 * X ^ t)
    (p : MvPolynomial (Fin k) R) (hp : ∀ a, p.degreeOf a < m + r) :
    gridPolynomial (reduce hr hn (gridCoeffs n p)) = gridReduce f p := by
  rw [reduce, axis_eq_gridAxisPass]
  symm
  refine gridReduce_eq_axisPass _ _ hn ?_ p hp
  intro j hj
  by_cases hjm : j.val < m
  · exact (column_low hr hn j hjm).trans (hl _ hjm).symm
  · let t : Fin r := ⟨j.val - m, by omega⟩
    have he : j = source hn t := Fin.ext (by simp only [source, t]; omega)
    rw [he, column_high]
    exact (hh _ t.isLt).symm

end RSFBase.TrinomialSweep

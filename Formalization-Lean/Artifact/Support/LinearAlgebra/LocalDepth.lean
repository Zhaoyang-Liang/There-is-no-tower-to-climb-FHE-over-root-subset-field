import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-! # Depth of local linear circuits on a finite space with an involution -/

noncomputable section
namespace RSFBase
open Matrix
open scoped ComplexConjugate

variable {ι : Type*}

/-- The conjugation-fixed real form H within the complex coordinate space. -/
def ConjVector (c : Equiv.Perm ι) (x : ι → ℂ) : Prop :=
  ∀ i, conj (x i) = x (c i)

/-- Simultaneous permutation of row and column indices conjugates entries. -/
def ConjMatrix (c : Equiv.Perm ι) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, conj (A i j) = A (c i) (c j)

/-- Distances on a finite graph with an involutive isometry. The last
condition gives a step along a shortest path between distinct vertices. -/
structure LocalGeometry (c : Equiv.Perm ι) (d : ι → ι → ℕ) : Prop where
  involutive : Function.Involutive c
  invariant : ∀ i j, d (c i) (c j) = d i j
  zero : ∀ i j, d i j = 0 ↔ i = j
  symm : ∀ i j, d i j = d j i
  triangle : ∀ i j k, d i k ≤ d i j + d j k
  step : ∀ i j, 0 < d i j → ∃ l, d i l ≤ 1 ∧ d l j < d i j

/-- Every nonzero entry connects indices at distance at most r. -/
def MatrixRadiusLE (d : ι → ι → ℕ) (r : ℕ) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, A i j ≠ 0 → d i j ≤ r

variable [Fintype ι] [DecidableEq ι]

/-- A uniform linear computation of depth at most r, parametrized by the
allowed diagonal weights and the allowed local matrices. Sharing and copying
are free. The two inputs to addition may first use 'mono' to match budgets. -/
inductive MatrixProgram (D : (ι → ℂ) → Prop) (L : Matrix ι ι ℂ → Prop)
    (d : ι → ι → ℕ) : ℕ → Matrix ι ι ℂ → Prop
  | input : MatrixProgram D L d 0 1
  | diag {r A} (v : ι → ℂ) (hv : D v) (p : MatrixProgram D L d r A) :
      MatrixProgram D L d r (diagonal v * A)
  | add {r A B} (p : MatrixProgram D L d r A) (q : MatrixProgram D L d r B) :
      MatrixProgram D L d r (A + B)
  | step {r A} (M : Matrix ι ι ℂ) (hM : L M) (hb : MatrixRadiusLE d 1 M)
      (p : MatrixProgram D L d r A) : MatrixProgram D L d (r + 1) (M * A)
  | mono {r s A} (p : MatrixProgram D L d r A) (h : r ≤ s) : MatrixProgram D L d s A

abbrev LocalProgram (c : Equiv.Perm ι) (d : ι → ι → ℕ) :=
  MatrixProgram (ConjVector c) (ConjMatrix c) d

abbrev ComplexLocalProgram (d : ι → ι → ℕ) :=
  MatrixProgram (fun _ => True) (fun _ => True) d

/-- The program only has to agree with A on the real form H. -/
def LinearDepthLE (c : Equiv.Perm ι) (d : ι → ι → ℕ) (r : ℕ) (A : Matrix ι ι ℂ) : Prop :=
  ∃ B, LocalProgram c d r B ∧ ∀ x, ConjVector c x → B *ᵥ x = A *ᵥ x

/-- The largest distance in the support, equal to zero for empty support. -/
def matrixRadius (d : ι → ι → ℕ) (A : Matrix ι ι ℂ) : ℕ :=
  (Finset.univ : Finset (ι × ι)).sup (fun p => if A p.1 p.2 = 0 then 0 else d p.1 p.2)

variable {c : Equiv.Perm ι} {d : ι → ι → ℕ} {A B : Matrix ι ι ℂ} {r s : ℕ}
    {D : (ι → ℂ) → Prop} {L : Matrix ι ι ℂ → Prop}

omit [DecidableEq ι] in
theorem matrixRadius_le_iff : matrixRadius d A ≤ r ↔ MatrixRadiusLE d r A := by
  rw [matrixRadius, Finset.sup_le_iff]
  constructor
  · intro h i j hij
    simpa only [ite_eq_right hij] using h (i,j) (Finset.mem_univ _)
  · rintro h ⟨i,j⟩ _
    change (if A i j = 0 then 0 else d i j) ≤ r
    split
    · exact Nat.zero_le _
    · exact h i j ‹_›

omit [DecidableEq ι] in
@[simp] theorem matrixRadius_zero (d : ι → ι → ℕ) : matrixRadius d 0 = 0 := by
  simp [matrixRadius]

/-- One local layer can increase the radius by at most one. -/
theorem MatrixProgram.radius (p : MatrixProgram D L d r A) (hg : LocalGeometry c d) :
    MatrixRadiusLE d r A := by
  induction p with
  | input =>
    intro i j h
    have he : i = j := by_contra fun hn => h (Matrix.one_apply_ne hn)
    exact (hg.zero i j).mpr he |>.le
  | diag v _ _ ih =>
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ih i j (right_ne_zero_of_mul h)
  | @add r A B _ _ ih ik =>
    intro i j h
    rw [Matrix.add_apply] at h
    by_cases ha : A i j = 0
    · rw [ha, zero_add] at h
      exact ik i j h
    · exact ih i j ha
  | step M _ hb _ ih =>
    intro i j h
    rw [Matrix.mul_apply] at h
    obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (hg.triangle i l j).trans ((Nat.add_le_add (hb i l (left_ne_zero_of_mul hl))
      (ih l j (right_ne_zero_of_mul hl))).trans_eq (Nat.add_comm _ _))
  | mono _ h ih => exact fun i j hij => (ih i j hij).trans h

omit [DecidableEq ι] in
theorem ConjMatrix.mul (hA : ConjMatrix c A) (hB : ConjMatrix c B) :
    ConjMatrix c (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  unfold ConjMatrix at hA hB
  simp only [map_mul, hA, hB]
  exact Equiv.sum_comp c (fun t => A (c i) t * B t (c j))

omit [DecidableEq ι] in
theorem ConjMatrix.mulVec (hA : ConjMatrix c A) {x : ι → ℂ} (hx : ConjVector c x) :
    ConjVector c (A *ᵥ x) := by
  intro i
  change conj (∑ t, A i t * x t) = ∑ t, A (c i) t * x t
  unfold ConjMatrix at hA
  unfold ConjVector at hx
  simp only [map_sum, map_mul, hA, hx]
  exact Equiv.sum_comp c (fun t => A (c i) t * x t)

omit [Fintype ι] in
theorem ConjVector.diagonal {v : ι → ℂ} (h : ConjVector c v) :
    ConjMatrix c (Matrix.diagonal v) := by
  intro i j
  by_cases he : i = j
  · subst j
    simpa using h i
  · rw [Matrix.diagonal_apply_ne _ he, Matrix.diagonal_apply_ne _ (c.injective.ne he), map_zero]

theorem LocalProgram.compatible (p : LocalProgram c d r A) : ConjMatrix c A := by
  induction p with
  | input =>
    intro i j
    simp [Matrix.one_apply, c.injective.eq_iff, apply_ite]
  | diag v hv _ ih => exact hv.diagonal.mul ih
  | add _ _ ih ik =>
    intro i j
    rw [Matrix.add_apply, map_add, ih, ik, Matrix.add_apply]
  | step _ hM _ _ ih => exact hM.mul ih
  | mono _ _ ih => exact ih

theorem LocalProgram.realizes (p : LocalProgram c d r A) : LinearDepthLE c d r A :=
  ⟨A, p, fun _ _ => rfl⟩

end RSFBase

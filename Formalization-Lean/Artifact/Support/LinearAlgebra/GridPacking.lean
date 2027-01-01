import Artifact.Support.Combinatorics.GridPacking
import Artifact.Support.LinearAlgebra.ConjugateSplit

/-! # Packing matrices and locality of their blocks -/

noncomputable section
namespace RSFBase.GridPacking
open Set Matrix

section Embedding
variable {I J P Q : Type*} [DecidableEq P] [DecidableEq Q]

/-- Place each value at its assigned index and fill all unused entries with zero. -/
def placement (e : I ↪ P) : Matrix P I ℂ :=
  Matrix.of fun p i => if p = e i then 1 else 0

theorem placement_mulVec [Fintype I] (e : I ↪ P) (v : I → ℂ) (i : I) :
    (placement e *ᵥ v) (e i) = v i := by
  classical
  simp [Matrix.mulVec, dotProduct, placement, e.injective.eq_iff]

theorem placement_mulVec_unused [Fintype I] (e : I ↪ P) (v : I → ℂ)
    (p : P) (hp : p ∉ Set.range e) : (placement e *ᵥ v) p = 0 := by
  have hn (i : I) : p ≠ e i := fun h => hp ⟨i, h.symm⟩
  simp [Matrix.mulVec, dotProduct, placement, hn]

theorem transpose_placement_mul [Fintype P] [DecidableEq I] (e : I ↪ P) :
    (placement e)ᵀ * placement e = 1 := by
  ext i j
  simp [Matrix.mul_apply, placement, Matrix.one_apply, e.injective.eq_iff, eq_comm]

/-- Nonzero entries of a packed matrix lift to nonzero entries in the
original matrix, with exactly the specified row and column addresses. -/
theorem placement_support [Fintype I] [Fintype J] (e : I ↪ P) (f : J ↪ Q)
    (A : Matrix I J ℂ) {p : P} {q : Q} (h : (placement e * A * (placement f)ᵀ) p q ≠ 0) :
    ∃ i j, e i = p ∧ f j = q ∧ A i j ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hq := right_ne_zero_of_mul hj
  have hi := left_ne_zero_of_mul hj
  rw [Matrix.mul_apply] at hi
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hp := left_ne_zero_of_mul hi
  refine ⟨i, j, ?_, ?_, right_ne_zero_of_mul hi⟩
  · by_contra hn
    exact hp (by simp [placement, Ne.symm hn])
  · by_contra hn
    exact hq (by simp [placement, Ne.symm hn])

end Embedding

variable {m k a b : ℕ}

/-- The stage packing matrix, with the array label first and the k-subset second. -/
def Q (hk : k ≤ m) (hab : a + b = k) :
    Matrix (Slot m k a b) (Grid m a b) ℂ := placement (packing hk hab)

theorem Q_mulVec (hk : k ≤ m) (hab : a + b = k) (v : Grid m a b → ℂ) (x : Grid m a b) :
    (Q hk hab *ᵥ v) (packing hk hab x) = v x :=
  placement_mulVec _ _ _

theorem Q_mulVec_unused (hk : k ≤ m) (hab : a + b = k) (v : Grid m a b → ℂ)
    (z : Slot m k a b) (hz : z ∉ Set.range (packing hk hab)) : (Q hk hab *ᵥ v) z = 0 :=
  placement_mulVec_unused _ _ _ hz

theorem transpose_Q_mul_Q (hk : k ≤ m) (hab : a + b = k) :
    (Q hk hab)ᵀ * Q hk hab = 1 := transpose_placement_mul _

variable (hk : k ≤ m) (hin : a + (b + 1) = k) (hout : a + 1 + b = k)
    (F : Matrix (Grid m (a + 1) b) (Grid m a (b + 1)) ℂ)

/-- The packed operator agrees with the original operator on packed inputs. -/
theorem packed_mulVec (v : Grid m a (b + 1) → ℂ) :
    (Q hk hout * F * (Q hk hin)ᵀ) *ᵥ (Q hk hin *ᵥ v) = Q hk hout *ᵥ (F *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, transpose_Q_mul_Q, Matrix.mul_one,
    Matrix.mulVec_mulVec]

/-- Fix an output label and an input label to select a square block. -/
def block (outLabel : Grid k (a + 1) b) (inLabel : Grid k a (b + 1)) :
    Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℂ :=
  (Q hk hout * F * (Q hk hin)ᵀ).submatrix (fun T => (outLabel, T)) (fun S => (inLabel, S))

/-- The support condition for one stage changing a column into a row. -/
def AxisSupport : Prop :=
  ∀ y x, F y x ≠ 0 → ∃ i j : Fin m,
    y.1.val = insert i x.1.val ∧ x.2.val = insert j y.2.val

/-- Each packed block has support on the diagonal and Johnson graph edges. -/
theorem block_radius (hF : AxisSupport F) (outLabel : Grid k (a + 1) b)
    (inLabel : Grid k a (b + 1)) :
    MatrixRadiusLE replacementDistance 1 (block hk hin hout F outLabel inLabel) := by
  intro T S h
  obtain ⟨y, x, hy, hx, hxy⟩ := placement_support (packing hk hout) (packing hk hin)
    F (p := (outLabel, T)) (q := (inLabel, S)) h
  obtain ⟨i, j, hi, hj⟩ := hF y x hxy
  have hT : position hk hout y = T := congrArg Prod.snd hy
  have hS : position hk hin x = S := congrArg Prod.snd hx
  rw [← hT, ← hS]
  exact position_adjacent hk hin hout y x hi hj

/-- Conjugation need not commute with packing. The two split blocks still
respect conjugation and both retain the same support radius. -/
theorem split_block_local (hF : AxisSupport F) (c : Equiv.Perm (Fin m))
    (hc : Function.Involutive c) (outLabel : Grid k (a + 1) b)
    (inLabel : Grid k a (b + 1)) :
    let τ := subsetConjugation k c
    let A := block hk hin hout F outLabel inLabel
    ConjMatrix τ (splitMatrixPlus τ A) ∧ ConjMatrix τ (splitMatrixMinus τ A) ∧
      MatrixRadiusLE replacementDistance 1 (splitMatrixPlus τ A) ∧
      MatrixRadiusLE replacementDistance 1 (splitMatrixMinus τ A) := by
  intro τ A
  have ht := subsetConjugation_involutive k c hc
  exact ⟨conjMatrix_splitPlus ht A, conjMatrix_splitMinus ht A,
    splitMatrix_radius (replacementDistance_geometry k c hc).invariant
      (block_radius hk hin hout F hF outLabel inLabel)⟩

end RSFBase.GridPacking

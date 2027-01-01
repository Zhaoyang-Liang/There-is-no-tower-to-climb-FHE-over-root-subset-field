import Artifact.Support.LinearAlgebra.GridPacking

/-! # Summing conjugation-split blocks by array label -/

noncomputable section
namespace RSFBase.GridPacking
open Matrix

variable {m k a b : ℕ}

/-- One array for each choice of sign and each label. -/
theorem card_split_labels (hab : a + b = k) :
    Nat.card (Bool × Grid k a b) = 2 * (k.choose a) ^ 2 := by
  rw [Nat.card_prod, card_labels hab]
  simp

/-- The array addressed by a single label. -/
def slice (u : Slot m k a b → ℂ) (l : Grid k a b) (T : Set.powersetCard (Fin m) k) : ℂ :=
  u (l, T)

private theorem split_sum {I J : Type*} [Fintype J] (c : Equiv.Perm I) (v : J → I → ℂ) :
    splitPlus c (∑ j, v j) = ∑ j, splitPlus c (v j) ∧
    splitMinus c (∑ j, v j) = ∑ j, splitMinus c (v j) := by
  constructor <;> funext i <;>
    simp only [splitPlus, splitMinus, Finset.sum_apply, map_sum, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]

variable (hk : k ≤ m) (hin : a + (b + 1) = k) (hout : a + 1 + b = k)
    (F : Matrix (Grid m (a + 1) b) (Grid m a (b + 1)) ℂ)

/-- Each output array sums the actions of the blocks over all input labels. -/
theorem packed_block_sum (v : Grid m a (b + 1) → ℂ) (r : Grid k (a + 1) b) :
    slice (Q hk hout *ᵥ (F *ᵥ v)) r =
      ∑ l, block hk hin hout F r l *ᵥ slice (Q hk hin *ᵥ v) l := by
  rw [← packed_mulVec hk hin hout F v]
  funext T
  rw [Finset.sum_apply]
  simp only [block, slice, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Fintype.sum_prod_type]

/-- The two sums computed from split blocks give the two parts of the actual
packed output. The placement map itself need not preserve conjugation. -/
theorem packed_split_output (c : Equiv.Perm (Fin m)) (hc : Function.Involutive c)
    (v : Grid m a (b + 1) → ℂ) (r : Grid k (a + 1) b) :
    let τ := subsetConjugation k c
    let w := slice (Q hk hout *ᵥ (F *ᵥ v)) r
    let u := slice (Q hk hin *ᵥ v)
    let A := block hk hin hout F r
    splitPlus τ w = ∑ l, (splitMatrixPlus τ (A l) *ᵥ splitPlus τ (u l) -
      splitMatrixMinus τ (A l) *ᵥ splitMinus τ (u l)) ∧
    splitMinus τ w = ∑ l, (splitMatrixPlus τ (A l) *ᵥ splitMinus τ (u l) +
      splitMatrixMinus τ (A l) *ᵥ splitPlus τ (u l)) := by
  intro τ w u A
  have hw : w = ∑ l, A l *ᵥ u l := packed_block_sum hk hin hout F v r
  have ht := subsetConjugation_involutive k c hc
  have h := split_sum τ (fun l => A l *ᵥ u l)
  rw [hw, h.1, h.2]
  exact ⟨Finset.sum_congr rfl fun l _ => (split_mulVec ht (A l) (u l)).1,
    Finset.sum_congr rfl fun l _ => (split_mulVec ht (A l) (u l)).2⟩

end RSFBase.GridPacking

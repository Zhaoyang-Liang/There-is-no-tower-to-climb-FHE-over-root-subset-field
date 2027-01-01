import Artifact.Article.Carry.NoWrap
import Artifact.Support.LinearAlgebra.SymmetricRowBound
import Artifact.Support.Analysis.ChangeSupNorm

/-! # Euclidean row estimates for the overflow polynomial (n:carrymain) -/

noncomputable section
namespace RSF
open RSFBase Matrix Module Set

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]

def carryMatrix (B S : Basis I ℤ R) (s : R) : Matrix I I ℤ :=
  S.toMatrix B * Algebra.leftMulMatrix B s

def productTable (B S : Basis I ℤ R) (i : I) : Matrix I I ℤ :=
  Matrix.of fun u v => S.repr (B u * B v) i

theorem carryMatrix_apply (B S : Basis I ℤ R) (s : R) (i u : I) :
    carryMatrix B S s i u = S.repr (s * B u) i := by
  simp only [carryMatrix, Matrix.mul_apply, Algebra.leftMulMatrix_eq_repr_mul]
  exact congrFun (Basis.toMatrix_mulVec_repr B S (s * B u)) i

omit [DecidableEq I] in
theorem productTable_apply (B S : Basis I ℤ R) (s : R) (i u : I) :
    (productTable B S i *ᵥ B.equivFun s) u = S.repr (s * B u) i := by
  have he : s * B u = ∑ j, B.equivFun s j • (B u * B j) := by
    calc
      _ = B u * (∑ j, B.equivFun s j • B j) := by rw [B.sum_equivFun, mul_comm]
      _ = _ := by rw [Finset.mul_sum]; simp only [mul_smul_comm]
  rw [he, mulVec, dotProduct]
  simp only [productTable, of_apply, map_sum, Finsupp.finsetSum_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {m k : ℕ} {h : k ≤ m} {B S : Basis (powersetCard (Fin m) k) ℤ R}

def carryFactor (k : ℕ) : ℝ := (k.factorial : ℝ)^2 * 3^k

theorem BasisArithmetic.productTable_row (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (i u : powersetCard (Fin m) k) :
    ∑ v, |productTable B S i u v| ≤ (k.factorial:ℤ)^2 * 3^k := by
  apply sum_abs_by_signs
  intro x hx
  let s := B.equivFun.symm x
  have hs : B.equivFun s = x := B.equivFun.apply_symm_apply x
  have hh : coefficientHeight (B.equivFun s) ≤ 1 := by
    rw [hs]
    exact coefficientHeight_le (by decide) hx
  have hb : ∑ j, |S.equivFun (B u) j| ≤ (k.factorial:ℤ) := by
    refine (sum_abs_change_le h _ _ (H.conversion (B u))).trans ?_
    simp [Basis.equivFun_self, apply_ite abs]
  rw [← hs, ← mulVec, productTable_apply, mul_comm s]
  refine (abs_le_coefficientHeight (S.equivFun (B u * s)) i).trans
    ((H.product_bound hm (B u) s).trans ?_)
  calc
    _ ≤ (k.factorial:ℤ) * 3^k * k.factorial * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hh
        (coefficientHeight_nonneg _) (by positivity)
    _ = _ := by ring

/-- The paper's Euclidean estimate for an arbitrary integral element.
For a ternary vector the final sum is exactly its Hamming weight. -/
theorem BasisArithmetic.carry_energy (H : BasisArithmetic h B S) (hm : 2 ≤ m)
    (s : R) (i : powersetCard (Fin m) k) :
    ∑ u, (carryMatrix B S s i u : ℝ)^2 ≤
      carryFactor k ^ 2 * ∑ u, (B.equivFun s u : ℝ)^2 := by
  have hs : ∀ u v, productTable B S i u v = productTable B S i v u := by
    intro u v
    simp only [productTable, of_apply, mul_comm (B u)]
  have he := symmetric_row_bound (productTable B S i) hs (by positivity :
    (0:ℤ) ≤ (k.factorial:ℤ)^2 * 3^k) (H.productTable_row hm i) (B.equivFun s)
  simp only [productTable_apply] at he
  simp only [carryMatrix_apply, carryFactor]
  exact_mod_cast he

end RSF

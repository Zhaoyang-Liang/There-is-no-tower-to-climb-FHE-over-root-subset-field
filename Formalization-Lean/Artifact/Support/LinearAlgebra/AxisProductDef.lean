import Artifact.Support.LinearAlgebra.AxisLayer

/-! # Successive application of the rectangular axis layers -/

noncomputable section
namespace RSFBase
open Set Matrix

variable {m : ℕ}

/-- The empty subset, used for the first and last axis. -/
def axisEmpty (m : ℕ) : powersetCard (Fin m) 0 := ⟨∅, rfl⟩

/-- Start with the identity on the second subset and apply the first `a` layers. -/
def axisProduct (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    (a b : ℕ) → a + b = k →
    Matrix (powersetCard (Fin m) a × powersetCard (Fin m) b) (powersetCard (Fin m) k) ℂ
  | 0, b, h => by
    have hb : b = k := by omega
    subst b
    exact Matrix.of fun y T => if y.2 = T then 1 else 0
  | a + 1, b, h => axisLayer a b A * axisProduct A k a (b + 1) (by omega)

theorem axisProduct_zero (A : Matrix (Fin m) (Fin m) ℂ) (k : ℕ)
    (y : powersetCard (Fin m) 0 × powersetCard (Fin m) k) (T : powersetCard (Fin m) k) :
    axisProduct A k 0 k (Nat.zero_add k) y T = if y.2 = T then 1 else 0 := by
  rw [axisProduct]
  rfl

theorem axisProduct_succ (A : Matrix (Fin m) (Fin m) ℂ) (k a b : ℕ)
    (h : a + 1 + b = k) :
    axisProduct A k (a + 1) b h = axisLayer a b A * axisProduct A k a (b + 1) (by omega) := by
  rw [axisProduct]

end RSFBase

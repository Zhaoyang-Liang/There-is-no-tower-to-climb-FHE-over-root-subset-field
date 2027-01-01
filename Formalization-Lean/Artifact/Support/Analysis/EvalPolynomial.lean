import Artifact.Support.Analysis.EvalGraph
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # A real polynomial and degree bound for the rounded numerical graph -/

noncomputable section
namespace RSFBase.EvalScale
open Polynomial

def polynomialOps : Ops ℝ[X] := ⟨0, (· + ·), Neg.neg, (· * ·)⟩

def degreeOps : Ops ℕ := ⟨0, max, id, (· + ·)⟩

/-- Includes the separately rounded constants and the effective fitted coefficients. -/
def Input.polynomial (a : Input) : ℝ[X] :=
  run polynomialOps a.graph (fun i => C (a.effective i)) 1 (C 2 * X)

def graphDegree (g : List Op) : ℕ := run degreeOps g (fun _ => 0) 0 1

theorem Input.natDegree_le (a : Input) : a.polynomial.natDegree ≤ graphDegree a.graph := by
  unfold polynomial graphDegree
  refine run_rel polynomialOps degreeOps (fun p n => natDegree p ≤ n) _ natDegree_zero.le ?_ ?_ ?_
    (fun i => (natDegree_C (a.effective i)).le) natDegree_one.le ?_
  · exact fun _ _ _ _ hp hq => (natDegree_add_le _ _).trans (max_le_max hp hq)
  · intro p n hp
    change (-p).natDegree ≤ n
    rwa [natDegree_neg]
  · exact fun _ _ _ _ hp hq => natDegree_mul_le.trans (Nat.add_le_add hp hq)
  · exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)

theorem Input.polynomial_apply (a : Input) (z : ℂ) : aeval z a.polynomial = a.value z := by
  unfold polynomial value
  refine run_rel _ _ (fun p v => aeval z p = v) _ (map_zero _) ?_ ?_ ?_ ?_ (map_one _) ?_
  · intro p x q y hp hq
    exact (map_add _ p q).trans (congrArg₂ (· + ·) hp hq)
  · intro p x hp
    exact (map_neg _ p).trans (congrArg Neg.neg hp)
  · intro p x q y hp hq
    exact (map_mul _ p q).trans (congrArg₂ (· * ·) hp hq)
  · intro i
    rw [aeval_C]
    rfl
  · simp only [map_mul, aeval_X, map_ofNat]

end RSFBase.EvalScale

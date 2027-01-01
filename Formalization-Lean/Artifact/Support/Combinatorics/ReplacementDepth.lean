import Artifact.Support.Combinatorics.ReplacementDistance
import Artifact.Support.LinearAlgebra.LocalBranches

/-! # Exact depth on the graph of k-subsets -/

namespace RSFBase
open Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k r : ℕ} {c : Equiv.Perm ι}
    {A : Matrix (powersetCard ι k) (powersetCard ι k) ℂ}

/-- A depth bound is equivalent to a bound on the number of replacements in
every nonzero entry, even if agreement is only required on the real form. -/
theorem replacementDepth_iff (hc : Function.Involutive c)
    (hA : ConjMatrix (subsetConjugation k c) A) :
    LinearDepthLE (subsetConjugation k c) replacementDistance r A ↔
    ∀ T S, A T S ≠ 0 → (T.val \ S.val).card ≤ r :=
  linearDepthLE_iff (replacementDistance_geometry k c hc) hA

/-- The least depth and the branch construction attaining it. -/
theorem replacementDepth_minimum (hc : Function.Involutive c)
    (hA : ConjMatrix (subsetConjugation k c) A) :
    let τ := subsetConjugation k c
    let n := matrixRadius replacementDistance A
    let P := walkMatrix replacementDistance n
    IsLeast {r | LinearDepthLE τ replacementDistance r A} n ∧
    (∑ S, orbitBranch τ P A S) = A ∧
    (∀ S, LocalProgram τ replacementDistance n (orbitBranch τ P A S)) ∧
    ∀ T, (Finset.univ.filter (fun S => orbitInput τ S T ≠ 0)).card =
      if τ T = T then 1 else 2 := by
  let hg := replacementDistance_geometry k c hc
  exact ⟨linearDepth_minimum hg hA,
    local_branch_realization hg hA (matrixRadius_le_iff.mp le_rfl)⟩

end RSFBase

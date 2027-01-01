import Artifact.Article.Bootstrap.EvalRecoveryUnpack

/-! # Agreement with evaluation on the two full branch arrays -/

namespace RSFBase
open scoped ComplexConjugate

/-- The two conjugate vectors are determined uniquely by their selected entries. -/
theorem conjugateBranches_eq_of_selected {ι : Type*} {c : Equiv.Perm ι}
    (hc : Function.Involutive c) {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hcε : ∀ i, ε (c i) = -ε i) {a b r : ι → ℂ}
    (ha : ConjVector c a) (hb : ConjVector c b)
    (hsel : ∀ i, (if ε i = 1 then a i else b i) = r i) :
    conjugateBranches c ε r = (a, b) := by
  have hr : r = fun i => if ε i = 1 then a i else b i := (funext hsel).symm
  subst r
  apply Prod.ext <;> funext i <;> rcases hε i with hi | hi <;>
    norm_num [conjugateBranches, hcε i, hi, ha (c i), hb (c i), hc i]

end RSFBase

namespace RSF
open RSFBase Set
open scoped ComplexConjugate

variable {m : ℕ}

/-- Any actual pair of conjugate-compatible outputs matching the selected
coordinates gives exactly the same real-only inverse transform. -/
theorem unpackEvalOutputs_eq_of_branches (hm : 3 ≤ m) (hev : Even m) (α : Fin m → ℂ)
    (F : ℂ → ℂ) (t e a b : powersetCard (Fin m) 3 → ℂ)
    (ha : ConjVector (subsetConjugation 3 Fin.revPerm) a)
    (hb : ConjVector (subsetConjugation 3 Fin.revPerm) b)
    (hsel : ∀ T, (if slotRecoverySign T = 1 then a T else b T) =
      F ((slotRecoverySign T : ℂ) * Complex.I * t T) ^ 64 - 1 + e T) :
    unpackEvalOutputs hm α F t e = unpackSlotBranches hm α a b := by
  have hi := subsetConjugation_involutive 3 (Fin.revPerm : Equiv.Perm (Fin m))
    (fun i => Fin.rev_rev i)
  have he := conjugateBranches_eq_of_selected hi slotRecoverySign_cases (slotRecoverySign_conj hev)
    ha hb hsel
  simp only [unpackEvalOutputs, he]

/-- For functions commuting with conjugation, in particular real polynomials,
the completion of outputs equals evaluating both complete input arrays. -/
theorem unpackEvalOutputs_eq_full_arrays (hm : 3 ≤ m) (α : Fin m → ℂ)
    (F : ℂ → ℂ) (hF : ∀ z, conj (F z) = F (conj z)) (t e : powersetCard (Fin m) 3 → ℂ) :
    let c := subsetConjugation 3 (Fin.revPerm : Equiv.Perm (Fin m))
    let y := conjugateBranches c slotRecoverySign (fun T => (slotRecoverySign T : ℂ) * Complex.I * t T)
    let d := conjugateBranches c slotRecoverySign e
    unpackEvalOutputs hm α F t e =
      unpackSlotBranches hm α (fun T => F (y.1 T) ^ 64 - 1 + d.1 T)
        (fun T => F (y.2 T) ^ 64 - 1 + d.2 T) := by
  intro c y d
  unfold unpackEvalOutputs
  dsimp only
  congr 1 <;> funext T <;> by_cases ht : slotRecoverySign T = 1 <;>
    simp [y, d, c, conjugateBranches, ht, hF]

end RSF

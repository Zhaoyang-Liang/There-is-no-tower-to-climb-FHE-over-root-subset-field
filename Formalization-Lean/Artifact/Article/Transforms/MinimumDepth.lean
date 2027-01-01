import Artifact.Support.Combinatorics.ReplacementDepth
import Artifact.Article.Encoding.SlotArithmetic

/-! # Minimum depth in the angular numbering of the trinomial roots -/

namespace RSF
open RSFBase RootSubsetFields Set Matrix
open scoped ComplexConjugate

/-- The linear circuit is tested only on outputs of real interpolation
coordinates. Its minimum depth equals the greatest replacement distance
of a nonzero entry, with one branch per real slot and two per complex slot. -/
theorem trinomial_minimum_depth {m k : ℕ} (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    ∃ g : Fin m ≃ Roots (trinomial m),
      let v := j ∘ root (trinomial m) ∘ g
      let τ := subsetConjugation k (Fin.revPerm : Equiv.Perm (Fin m))
      (∀ i, conj (v i) = v i.rev ∧ sectorCenter m (v i) = indexedCenter i) ∧
      (∀ y : powersetCard (Fin m) k → ℂ,
        (∀ J, (((monomialMatrix h v)⁻¹ *ᵥ y) J).im = 0) ↔ ConjVector τ y) ∧
      ∀ A : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℂ, ConjMatrix τ A →
        let n := matrixRadius replacementDistance A
        let P := walkMatrix replacementDistance n
        IsLeast {r | ∃ B, LocalProgram τ replacementDistance r B ∧
          ∀ y, (∀ J, (((monomialMatrix h v)⁻¹ *ᵥ y) J).im = 0) → B *ᵥ y = A *ᵥ y} n ∧
        (∑ S, orbitBranch τ P A S) = A ∧
        (∀ S, LocalProgram τ replacementDistance n (orbitBranch τ P A S)) ∧
        ∀ T, (Finset.univ.filter (fun S => orbitInput τ S T ≠ 0)).card =
          if τ T = T then 1 else 2 := by
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  refine ⟨g, ?_⟩
  intro v τ
  have hv : Function.Injective v := j.injective.comp ((distinct (trinomial m)).comp g.injective)
  have hH (y : powersetCard (Fin m) k → ℂ) :
      (∀ J, (((monomialMatrix h v)⁻¹ *ᵥ y) J).im = 0) ↔ ConjVector τ y :=
    monomialMatrix_inverse_real_iff h hv (fun i => (hg i).1) y
  refine ⟨hg, hH, ?_⟩
  intro A hA n P
  have hc : Function.Involutive (Fin.revPerm : Equiv.Perm (Fin m)) := fun i => Fin.rev_rev i
  obtain ⟨hmin, hbranches⟩ := replacementDepth_minimum hc hA
  refine ⟨?_, hbranches⟩
  simpa only [LinearDepthLE, hH] using hmin

end RSF

import Artifact.Support.LinearAlgebra.AdditiveCompoundSupport
import Mathlib.Data.Complex.Basic
import Artifact.Support.Combinatorics.ReplacementDistance

/-! # Locality of additive compounds -/

noncomputable section
open Matrix RSFBase Set

namespace RSFBase

variable {ι : Type*}

/-- Every additive compound reads at most one replacement away. -/
theorem additiveCompound_radius_one [Fintype ι] [LinearOrder ι] (k : ℕ)
    (A : Matrix ι ι ℂ) : MatrixRadiusLE replacementDistance 1 (additiveCompound k A) := by
  intro T U h
  rcases additiveCompound_support A T U h with rfl | ⟨i, hi, j, hj, he⟩
  · rw [replacementDistance, Finset.sdiff_self, Finset.card_empty]
    exact Nat.zero_le _
  · rw [replacementDistance, he, Finset.sdiff_insert_of_notMem hj,
      Finset.sdiff_erase_self hi, Finset.card_singleton]

/-- Unrestricted complex programs may apply any constant scalar locally. -/
theorem ComplexLocalProgram.smul [Fintype ι] [DecidableEq ι] {d : ι → ι → ℕ}
    {r : ℕ} {M : Matrix ι ι ℂ} (c : ℂ) (p : ComplexLocalProgram d r M) :
    ComplexLocalProgram d r (c • M) := by
  have he : Matrix.diagonal (fun _ => c) * M = c • M := by
    ext i j
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  rw [← he]
  exact .diag _ trivial p

/-- A nonzero entry between disjoint k-subsets requires k local layers. -/
theorem ComplexLocalProgram.le_of_disjoint [Fintype ι] [DecidableEq ι] {k r : ℕ}
    {M : Matrix (powersetCard ι k) (powersetCard ι k) ℂ}
    (p : ComplexLocalProgram replacementDistance r M)
    {T U : powersetCard ι k} (hd : Disjoint T.val U.val) (hn : M T U ≠ 0) :
    k ≤ r := by
  have hg := replacementDistance_geometry k (Equiv.refl ι) (fun _ => rfl)
  have he := p.radius hg T U hn
  rwa [replacementDistance, Finset.sdiff_eq_self_of_disjoint hd, powersetCard.card_eq] at he

end RSFBase

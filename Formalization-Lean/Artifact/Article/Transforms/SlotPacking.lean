import Artifact.Article.Encoding.Slots
import Artifact.Article.Bases.SchurConjugation
import Artifact.Support.LinearAlgebra.RealPacking
import Artifact.Support.LinearAlgebra.PeriodicTransform

/-! # Conjugate splitting and real packing for Schur evaluation -/

noncomputable section
namespace RSF
open RSFBase Matrix Set
open scoped ComplexConjugate Real

variable {m k : ℕ}

/-- Lexicographic comparison with the conjugate subset determines the packing sign. -/
def slotPackingSign (m k : ℕ) : powersetCard (Fin m) k → ℂ :=
  packingSign (subsetConjugation k Fin.revPerm) (sortedIndices (Equiv.refl (Fin m)))

theorem slotPackingSign_conj (m k : ℕ) :
    ConjVector (subsetConjugation k Fin.revPerm) (slotPackingSign m k) :=
  conjVector_packingSign (subsetConjugation_involutive k Fin.revPerm (fun i => Fin.rev_rev i)) _

/-- Odd-cardinality subsets of evenly many roots are never fixed. The positive
sign occurs exactly on the representatives defined by the slot convention. -/
theorem slotPackingSign_odd (hev : Even m) (hk : Odd k) (T : powersetCard (Fin m) k) :
    (T ∈ slotReps (Equiv.refl (Fin m)) Fin.revPerm k ∧ slotPackingSign m k T = Complex.I) ∨
    (T ∉ slotReps (Equiv.refl (Fin m)) Fin.revPerm k ∧ slotPackingSign m k T = -Complex.I) := by
  let c := subsetConjugation k (Fin.revPerm : Equiv.Perm (Fin m))
  let key := sortedIndices (k := k) (Equiv.refl (Fin m))
  have hf (i : Fin m) : Fin.revPerm i ≠ i := by
    intro he
    have h := congrArg Fin.val he
    rw [Fin.revPerm_apply, Fin.val_rev] at h
    obtain ⟨t, ht⟩ := hev
    omega
  have hne : c T ≠ T := by
    intro he
    exact map_ne_of_odd Fin.revPerm (fun i => Fin.rev_rev i) hf T.val
      (by rwa [powersetCard.card_eq]) (congrArg Subtype.val he)
  have hn : key T ≠ key (c T) := fun he =>
    hne (sortedIndices_injective (Equiv.refl _) he.symm)
  change (key T ≤ key (c T) ∧ packingSign c key T = Complex.I) ∨
    (¬key T ≤ key (c T) ∧ packingSign c key T = -Complex.I)
  rcases lt_or_gt_of_ne hn with ht | ht
  · exact Or.inl ⟨ht.le, packingSign_left T ht⟩
  · exact Or.inr ⟨ht.not_ge, packingSign_right T ht⟩

/-- Real and imaginary coefficient blocks separately evaluate to conjugate vectors. -/
theorem schur_conjugate_split (h : k ≤ m) {α : Fin m → ℂ}
    (hc : ∀ i, conj (α i) = α i.rev) (z : powersetCard (Fin m) k → ℂ) :
    let c := subsetConjugation k (Fin.revPerm : Equiv.Perm (Fin m))
    let S := schurMatrix h α
    let x := S *ᵥ z
    ConjVector c (splitPlus c x) ∧ ConjVector c (splitMinus c x) ∧
      splitPlus c x = S *ᵥ (fun i => ((z i).re : ℂ)) ∧
      splitMinus c x = S *ᵥ (fun i => ((z i).im : ℂ)) := by
  intro c S x
  have hi : Function.Involutive c := subsetConjugation_involutive k Fin.revPerm (fun i => Fin.rev_rev i)
  exact ⟨conjVector_splitPlus hi x, conjVector_splitMinus hi x,
    split_mulVec_of_conj_rows hi S (conj_schurMatrix h hc) z⟩

/-- Both split matrices remain supported on the diagonal and one-replacement edges. -/
theorem slot_split_local (A : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℂ)
    (h : MatrixRadiusLE replacementDistance 1 A) :
    let c := subsetConjugation k (Fin.revPerm : Equiv.Perm (Fin m))
    ConjMatrix c (splitMatrixPlus c A) ∧ MatrixRadiusLE replacementDistance 1 (splitMatrixPlus c A) ∧
    ConjMatrix c (splitMatrixMinus c A) ∧ MatrixRadiusLE replacementDistance 1 (splitMatrixMinus c A) := by
  intro c
  have hg : LocalGeometry c replacementDistance :=
    replacementDistance_geometry k Fin.revPerm (fun i => Fin.rev_rev i)
  obtain ⟨hp, hm⟩ := splitMatrix_radius hg.invariant h
  exact ⟨conjMatrix_splitPlus hg.involutive A, hp, conjMatrix_splitMinus hg.involutive A, hm⟩

/-- Packing, applying exact sine separately and recombining loses neither
member of a pair and also handles the fixed slots at even levels. -/
theorem slot_sine_unpack {J : ℝ} (hJ : 0 ≤ J)
    (x : powersetCard (Fin m) k → ℝ) (h : powersetCard (Fin m) k → ℤ) :
    let c := subsetConjugation k (Fin.revPerm : Equiv.Perm (Fin m))
    let key := sortedIndices (k := k) (Equiv.refl (Fin m))
    let y := fun i => (((x i + h i) / (J + 2) : ℝ) : ℂ)
    let a := idealEvalMod J (packFirst c key y)
    let b := idealEvalMod J (packSecond c key y)
    unpackPlus a b + Complex.I • unpackMinus (slotPackingSign m k) a b =
      fun i => (Real.sin (2 * π * x i) : ℂ) := by
  intro c key y a b
  let F := fun z : ℂ => Complex.sin (((2 * π * (J + 2) : ℝ) : ℂ) * z)
  let f := fun t : ℝ => Real.sin (2 * π * (J + 2) * t)
  have hF (t : ℝ) : F t = (f t : ℂ) := by
    unfold F f
    simp only [Complex.ofReal_sin, Complex.ofReal_mul]
  have he := unpack_real_map (sortedIndices_injective (k := k) (Equiv.refl (Fin m))) c
    (fun i => (x i + h i) / (J + 2)) f F hF
  refine he.trans ?_
  exact (funext fun i => (hF ((x i + h i) / (J + 2))).symm).trans (idealEvalMod_lift hJ x h)

end RSF

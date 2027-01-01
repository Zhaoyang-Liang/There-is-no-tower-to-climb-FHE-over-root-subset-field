import Artifact.Support.LinearAlgebra.PairedInterpolation
import Artifact.Support.Polynomial.CrossProduct
import Artifact.Support.RootSubsetFields.Elementary
import Artifact.Article.Bases.SchurConjugation
import Artifact.Article.Encoding.Slots

/-! # Triple interpolation weights and positivity of the Schur row norms -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Set Matrix
open scoped ComplexConjugate

variable {m : ℕ} {v : Fin m → ℂ}

/-- Lexicographically first triples in the conjugate pairs. -/
def tripleReps (m : ℕ) : Set (powersetCard (Fin m) 3) :=
  slotReps (Equiv.refl _) Fin.revPerm 3

theorem tripleReps_iff (hev : Even m) (T : powersetCard (Fin m) 3) :
    T ∈ tripleReps m ↔ subsetConjugation 3 Fin.revPerm T ∉ tripleReps m := by
  refine slotReps_iff (Equiv.refl _) Fin.revPerm (fun i => Fin.rev_rev i) ?_ (by decide) T
  intro i hi
  have e : i.rev.val = i.val := congrArg Fin.val hi
  rw [Fin.val_rev] at e
  obtain ⟨n, hn⟩ := hev
  omega

theorem tripleReps_nonempty (h : 3 ≤ m) (hev : Even m) : Nonempty (tripleReps m) := by
  let T := powersetCard.ofFinEmb 3 _ (Fin.castLEEmb h)
  by_cases hT : T ∈ tripleReps m
  · exact ⟨⟨T, hT⟩⟩
  · exact ⟨⟨_, not_not.mp (mt (tripleReps_iff hev T).mpr hT)⟩⟩

/-- Coefficients of the monic product over the complementary roots. -/
def tripleL (v : Fin m → ℂ) (T : powersetCard (Fin m) 3) (j : Fin (m - 3 + 1)) : ℂ :=
  (subsetPoly v T.valᶜ).coeff j.val

/-- Normalization of the interpolation column. -/
def tripleC (v : Fin m → ℂ) (T : powersetCard (Fin m) 3) : ℂ :=
  (crossProduct v T.val)⁻¹

/-- The matrix of the cubic constraints on the chosen representatives. -/
def tripleA (v : Fin m → ℂ) (D : Set (powersetCard (Fin m) 3)) :
    Matrix D (Fin (m - 3 + 1)) ℝ :=
  tripleCoeffWeights D (tripleC v) (tripleL v)

/-- Euclidean lengths of the actual Schur evaluation rows. -/
def tripleR (h : 3 ≤ m) (v : Fin m → ℂ) (D : Set (powersetCard (Fin m) 3)) (T : D) : ℝ :=
  Real.sqrt (∑ J, ‖schurMatrix h v T J‖ ^ 2)

theorem tripleA_apply (v : Fin m → ℂ) (D : Set (powersetCard (Fin m) 3))
    (T : D) (j : Fin (m - 3 + 1)) :
    tripleA v D T j = 2 * ‖tripleC v T‖ * ‖tripleL v T j‖ ^ 3 := rfl

theorem tripleA_nonneg (v : Fin m → ℂ) (D : Set (powersetCard (Fin m) 3))
    (T : D) (j : Fin (m - 3 + 1)) : 0 ≤ tripleA v D T j := by
  rw [tripleA_apply]
  positivity

theorem tripleL_last (v : Fin m → ℂ) (T : powersetCard (Fin m) 3) :
    tripleL v T (Fin.last (m - 3)) = 1 := by
  have hd : (subsetPoly v T.valᶜ).natDegree = m - 3 := by
    rw [natDegree_subsetPoly, Finset.card_compl, Fintype.card_fin, powersetCard.card_eq]
  change (subsetPoly v T.valᶜ).coeff (m - 3) = 1
  rw [← hd]
  exact (Polynomial.monic_prod_X_sub_C v T.valᶜ).coeff_natDegree

/-- Even the highest-degree column is positive in every row. -/
theorem tripleA_last_pos (hv : Function.Injective v) (D : Set (powersetCard (Fin m) 3))
    (T : D) : 0 < tripleA v D T (Fin.last (m - 3)) := by
  rw [tripleA_apply, tripleL_last, norm_one, one_pow, mul_one]
  exact mul_pos (by norm_num) (norm_pos_iff.mpr (inv_ne_zero (crossProduct_ne_zero hv _)))

theorem tripleA_exists_pos (hv : Function.Injective v) (D : Set (powersetCard (Fin m) 3))
    [Nonempty D] : ∃ T j, 0 < tripleA v D T j := by
  obtain ⟨T⟩ := ‹Nonempty D›
  exact ⟨T, _, tripleA_last_pos hv D T⟩

theorem tripleR_pos (h : 3 ≤ m) (hv : Function.Injective v)
    (D : Set (powersetCard (Fin m) 3)) (T : D) : 0 < tripleR h v D T :=
  sqrt_sum_sq_row_pos (isUnit_det_schurMatrix h hv) T.val

end RSF

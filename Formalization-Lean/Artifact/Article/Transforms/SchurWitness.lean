import Artifact.Article.Bases.SchurTrace
import Artifact.Article.Bases.SchurDeterminant

/-! # The rectangular Schur column and its dual row -/

noncomputable section
namespace RSF
open Matrix RSFBase Set

variable {k m : ℕ} {F : Type*} [Field F]

/-- The index of the rectangular tuple with every entry equal to m - k. -/
def schurTopIndex (h : k ≤ m) : powersetCard (Fin m) k :=
  tupleSubsetEquiv h ⟨fun _ => Fin.last (m - k), monotone_const⟩

/-- The rectangular Schur polynomial is a power of the product of the variables. -/
theorem schurMatrix_top (h : k ≤ m) {v : Fin m → F} (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) :
    schurMatrix h v T (schurTopIndex h) = ∏ i, selectedValues v T i ^ (m - k) := by
  rw [schurMatrix, of_apply, schurTopIndex, Equiv.symm_apply_apply, schurValue]
  have he :
      (Matrix.of fun i j : Fin k => selectedValues v T i ^ (m - k + j.val)) =
        Matrix.diagonal (fun i => selectedValues v T i ^ (m - k)) *
          vandermonde (selectedValues v T) := by
    ext i j
    rw [of_apply, diagonal_mul, vandermonde_apply, pow_add]
  change (Matrix.of fun i j : Fin k => selectedValues v T i ^ (m - k + j.val)).det /
      (vandermonde (selectedValues v T)).det = _
  rw [he, det_mul, det_diagonal, mul_div_cancel_right₀ _ (selected_vandermonde_ne_zero hv T)]

/-- The weighted Schur sum identifies an entire row of the inverse matrix. -/
theorem schurMatrix_inv_top (hm : 2 ≤ m) (hk : 1 ≤ k) (h : k ≤ m) {v : Fin m → F}
    (hv : Function.Injective v) (T : powersetCard (Fin m) k) :
    (schurMatrix h v)⁻¹ (schurTopIndex h) T = (crossProduct v T.val)⁻¹ := by
  let w : powersetCard (Fin m) k → F := fun U => (crossProduct v U.val)⁻¹
  have hu : IsUnit (schurMatrix h v).det := by
    rw [det_schurMatrix hm hk h hv]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hv))
  have hrow : w ᵥ* schurMatrix h v =
      (1 : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) F) (schurTopIndex h) := by
    funext J
    have hp : (∀ i, ((tupleSubsetEquiv h).symm J i).val = m - k) ↔ schurTopIndex h = J := by
      constructor
      · intro hp
        apply (tupleSubsetEquiv h).symm.injective
        rw [schurTopIndex, Equiv.symm_apply_apply]
        exact OrderHom.ext _ _ (funext fun i => Fin.ext (hp i).symm)
      · rintro rfl
        rw [schurTopIndex, Equiv.symm_apply_apply]
        exact fun i => rfl
    simp only [Matrix.vecMul, dotProduct, w, ← div_eq_inv_mul,
      schurMatrix_sum_div_crossProduct h hv, Matrix.one_apply, hp]
  have he := congrArg (fun row => row ᵥ* (schurMatrix h v)⁻¹) hrow
  rw [vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one] at he
  change w = ((1 : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) F) *
      (schurMatrix h v)⁻¹) (schurTopIndex h) at he
  rw [Matrix.one_mul] at he
  exact congrFun he.symm T

/-- With at least twice as many labels as selected indices, the rectangular
column and its dual row witness full replacement distance in both directions. -/
theorem exists_disjoint_schurMatrix_ne_zero (hm : 2 * k ≤ m) (hk : 1 ≤ k) (h : k ≤ m)
    {v : Fin m → F} (hv : Function.Injective v) (hn : ∀ i, v i ≠ 0) :
    ∃ T I : powersetCard (Fin m) k, Disjoint T.val I.val ∧
      schurMatrix h v T I ≠ 0 ∧ (schurMatrix h v)⁻¹ I T ≠ 0 := by
  have hc : k ≤ (schurTopIndex h).valᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, (schurTopIndex h).property]
    omega
  obtain ⟨t, hsub, hcard⟩ := Finset.exists_subset_card_eq hc
  let T : powersetCard (Fin m) k := ⟨t, hcard⟩
  refine ⟨T, schurTopIndex h, Finset.disjoint_left.mpr (fun _ hi =>
    Finset.mem_compl.mp (hsub hi)), ?_, ?_⟩
  · rw [schurMatrix_top h hv]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn _)
  · rw [schurMatrix_inv_top (by omega) hk h hv]
    exact inv_ne_zero (crossProduct_ne_zero hv _)

end RSF

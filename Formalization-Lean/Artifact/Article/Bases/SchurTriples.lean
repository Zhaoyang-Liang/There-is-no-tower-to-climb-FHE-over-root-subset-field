import Artifact.Article.Certificates.SchurRowFactors
import Artifact.Article.Fields.RootLocations

/-! # Transport of ordered determinant bounds to arbitrary Schur rows -/

namespace RSF
open RSFBase Matrix Set

/-- Changing the enumeration of the roots only permutes the selected rows.
Both Gram determinants are invariant under this simultaneous reindexing. -/
theorem schur_ratio_of_ordered {k m : ℕ} (hm : 2 ≤ m) (e : Fin m ≃ ComplexRoots m)
    {B : ℝ} (hb : ∀ u : Fin k → Fin m, StrictMono u →
      let W := (vandermonde (fun i => (e i).val)).submatrix u id
      ‖(W * Wᵀ).det‖ / (W * Wᴴ).det.re < B)
    {v : Fin m → ℂ} (hv : Function.Injective v) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (T : powersetCard (Fin m) k) :
    let W := (vandermonde v).submatrix (powersetCard.ofFinEmbEquiv.symm T) id
    ‖(W * Wᵀ).det‖ / (W * Wᴴ).det.re < B := by
  intro W
  let r : Fin m → ComplexRoots m := fun i => ⟨v i, by
    refine Polynomial.mem_rootSet.mpr ⟨(trinomial_irreducible hm).ne_zero, ?_⟩
    simp only [trinomial, map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    norm_num
    exact hr i⟩
  have hinj : Function.Injective r := fun _ _ h => hv (congrArg Subtype.val h)
  let f := powersetCard.ofFinEmbEquiv.symm T
  let u := e.symm ∘ r ∘ f
  have hu : Function.Injective u := e.symm.injective.comp (hinj.comp f.injective)
  let σ := Tuple.sort u
  have hσ : StrictMono (u ∘ σ) :=
    (Tuple.monotone_sort u).strictMono_of_injective (hu.comp σ.injective)
  have hW : (vandermonde (fun i => (e i).val)).submatrix (u ∘ σ) id = W.submatrix σ id := by
    ext i j
    simp only [submatrix_apply, vandermonde_apply, Function.comp_apply, u, e.apply_symm_apply]
    rfl
  have h := hb _ hσ
  dsimp only at h
  rw [hW] at h
  change ‖((W * Wᵀ).submatrix σ σ).det‖ / ((W * Wᴴ).submatrix σ σ).det.re < B at h
  rwa [det_submatrix_equiv_self, det_submatrix_equiv_self] at h

/-- U33. It suffices to bound the ratio of the two determinants on increasing triples
for any one enumeration of the complex roots. -/
theorem schur_real_bound_of_ordered {m : ℕ} (hm : 3 ≤ m) (e : Fin m ≃ ComplexRoots m)
    (hb : ∀ u : Fin 3 → Fin m, StrictMono u →
      let W := (vandermonde (fun i => (e i).val)).submatrix u id
      ‖(W * Wᵀ).det‖ / (W * Wᴴ).det.re < 5183 / 15625)
    {v : Fin m → ℂ} (hv : Function.Injective v) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (T : powersetCard (Fin m) 3) :
    let s := schurMatrix hm v T
    ‖realRowOperator s‖ < 102 / 125 * Real.sqrt (∑ U, ‖s U‖ ^ 2) := by
  intro s
  have hs : 0 < ∑ U, ‖s U‖ ^ 2 := schurMatrix_row_sq_pos hm hv T
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, ← div_lt_iff₀ (pow_pos (Real.sqrt_pos.mpr hs) 2)]
  rw [schur_row_factor_ratio hm hv T]
  have h := schur_ratio_of_ordered (by omega) e hb hv hr T
  dsimp only at h
  linarith only [h]

end RSF

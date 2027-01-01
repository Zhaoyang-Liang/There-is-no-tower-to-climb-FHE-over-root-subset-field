import Artifact.Article.Bases.IntegralEvaluation
import Artifact.Article.Bases.RowNorms
import Artifact.Support.LinearAlgebra.OperatorReindex

/-! # Root relabelling and the monomial evaluation condition number -/

namespace RSF
open RSFBase Set Matrix
open scoped Matrix.Norms.L2Operator

variable {m k : ℕ}

/-- Any list of distinct roots of the trinomial can be reordered into the
sector labelling used by the analytic estimates. -/
theorem exists_sector_permutation (hm : 2 ≤ m) (hev : Even m) (v : Fin m → ℂ)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, sectorCenter m ((v ∘ σ) i) = indexedCenter i := by
  choose g hg using fun j => exists_indexedCenter (by omega : 0 < m)
    (sectorCenter_pow hm hev (hr j))
  have hg' : Function.Injective g := fun i j h =>
    hv (sector_unique hm hev (hr i) (hr j) (by rw [hg, hg, h]))
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg')
  exact ⟨e.symm, fun i => (hg _).trans (congrArg indexedCenter (e.apply_symm_apply i))⟩

/-- Relabelling sends each selected list to the new increasing list, up to a
permutation of the k slots. -/
theorem selectedValues_permute {R : Type*} (v : Fin m → R) (σ : Equiv.Perm (Fin m))
    (T : powersetCard (Fin m) k) :
    ∃ τ : Equiv.Perm (Fin k), selectedValues v (powersetCard.map k σ.toEmbedding T) =
      selectedValues (v ∘ σ) T ∘ τ := by
  let u := (powersetCard.ofFinEmbEquiv.symm T).toEmbedding
  let w := u.trans σ.toEmbedding
  let τ := Tuple.sort w
  let e := OrderEmbedding.ofStrictMono (w ∘ τ)
    ((Tuple.monotone_sort w).strictMono_of_injective (w.injective.comp τ.injective))
  have hu : Finset.univ.map u = T.val :=
    congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply T)
  have he : powersetCard.ofFinEmbEquiv e = powersetCard.map k σ.toEmbedding T := by
    apply Subtype.ext
    change Finset.univ.map (τ.toEmbedding.trans w) = T.val.map σ.toEmbedding
    rw [← Finset.map_map, Finset.map_univ_equiv, ← hu, Finset.map_map]
  refine ⟨τ, ?_⟩
  rw [← he, selectedValues, Equiv.symm_apply_apply]
  rfl

/-- Only the rows are permuted. This is valid even for repeated values of v. -/
theorem monomialMatrix_permute (h : k ≤ m) {R : Type*} [CommRing R] (v : Fin m → R)
    (σ : Equiv.Perm (Fin m)) :
    ∃ π : Equiv.Perm (powersetCard (Fin m) k),
      monomialMatrix h (v ∘ σ) =
        (monomialMatrix h v).submatrix π (Equiv.refl (powersetCard (Fin m) k)) := by
  let π := powersetCard.map k σ.toEmbedding
  have hinj : Function.Injective π := fun _ _ e =>
    Subtype.ext (Finset.map_injective σ.toEmbedding (congrArg Subtype.val e))
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hinj), ?_⟩
  ext T J
  obtain ⟨τ, hτ⟩ := selectedValues_permute v σ T
  change monomialMatrix h (v ∘ σ) T J = monomialMatrix h v (powersetCard.map k σ.toEmbedding T) J
  simp only [monomialMatrix, Matrix.of_apply, hτ, monomialSymmValue_comp]

/-- The operator norms of both the evaluation matrix and its inverse are
independent of the labelling of the roots. -/
theorem monomialMatrix_permute_norms (h : k ≤ m) (v : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    ‖monomialMatrix h (v ∘ σ)‖ = ‖monomialMatrix h v‖ ∧
      ‖(monomialMatrix h (v ∘ σ))⁻¹‖ = ‖(monomialMatrix h v)⁻¹‖ := by
  obtain ⟨π, hπ⟩ := monomialMatrix_permute h v σ
  rw [hπ, Matrix.inv_submatrix_equiv, l2_opNorm_submatrix_equiv, l2_opNorm_submatrix_equiv]
  exact ⟨rfl, rfl⟩

/-- Consequently the product defining the Euclidean condition number
is unchanged by arbitrary permutations of the root labels. -/
theorem monomialMatrix_condition_permute (h : k ≤ m) (v : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    ‖monomialMatrix h (v ∘ σ)‖ * ‖(monomialMatrix h (v ∘ σ))⁻¹‖ =
      ‖monomialMatrix h v‖ * ‖(monomialMatrix h v)⁻¹‖ := by
  obtain ⟨h₁, h₂⟩ := monomialMatrix_permute_norms h v σ
  rw [h₁, h₂]

end RSF

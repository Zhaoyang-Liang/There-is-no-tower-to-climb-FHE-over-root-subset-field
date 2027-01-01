import Artifact.Article.Bases.IntegralCoordinates
import Artifact.Support.RootSubsetFields.OrderedEmbeddings
import Artifact.Article.Bases.Evaluation

/-! # Evaluating the integral coordinate bases under all embeddings -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Set Matrix Module

variable {m k : ℕ}

/-- The monomial evaluation matrix, with the same column labels as the Schur matrix. -/
def monomialMatrix (h : k ≤ m) {L : Type*} [CommRing L] (v : Fin m → L) :
    Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) L :=
  Matrix.of fun U J =>
    monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) (selectedValues v U)

/-- For any choice of root labels, the embedding matrices of the actual
integral bases satisfy the change-of-basis and scaled minor identities. -/
theorem trinomial_evaluationByMinors (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (T : Finset (Roots (trinomial m))) (t : Fin k ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T)
    (g : Fin m ≃ Roots (trinomial m)) (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    let v := j ∘ root p ∘ g
    let c := (Real.sqrt m : ℂ)⁻¹
    let V := c • vandermonde v
    let E := rowFactors k c v
    ∃ (b s : Basis (RectTuple k m) ℤ (coefficientRing (root p) T))
      (e : powersetCard (Fin m) k ≃ (rootField p T →ₐ[ℚ] ℂ)),
      let B := b.reindex (tupleSubsetEquiv h)
      let S := s.reindex (tupleSubsetEquiv h)
      let R := S.toMatrix B
      (∀ a, ((b a).val : p.SplittingField) =
        monomialSymmValue (fun i => (a i).val) (root p ∘ t)) ∧
      (∀ a, ((s a).val : p.SplittingField) = schurValue a (root p ∘ t)) ∧
      (Matrix.of fun U J => e U (B J).val) = monomialMatrix h v ∧
      (Matrix.of fun U J => e U (S J).val) = schurMatrix h v ∧
      (∀ U, ∃ f : p.SplittingField →ₐ[ℚ] ℂ, (∀ y, e U y = f y.val) ∧
        (∀ i, f (root p (t i)) = j (root p (g (powersetCard.ofFinEmbEquiv.symm U i))))) ∧
      IsUnit R ∧
      monomialMatrix h v = schurMatrix h v * R.map (algebraMap ℤ ℂ) ∧
      schurMatrix h v = E⁻¹ * compound k V ∧
      (schurMatrix h v)⁻¹ = compound k (V⁻¹) * E := by
  intro p v c V E
  let _ : p.IsSplittingField ℚ p.SplittingField := Polynomial.IsSplittingField.splittingField p
  let _ : IsGalois ℚ p.SplittingField :=
    IsGalois.of_separable_splitting_field (trinomial_irreducible hm).separable
  obtain ⟨b, s, hb, hs⟩ := integralCoordinates hm hev h T t ht
  obtain ⟨e, he⟩ := orderedEmbeddings (action p) (acts p) (distinct p)
    (trinomial_full_action hm hev) T t ht g j
  let ev (U : powersetCard (Fin m) k) : coefficientRing (root p) T →ₗ[ℤ] ℂ :=
    ((e U).toRingHom.toIntAlgHom.comp (coefficientRing (root p) T).val).toLinearMap
  refine ⟨b, s, e, ?_⟩
  intro B S R
  have hB : (Matrix.of fun U J => ev U (B J)) = monomialMatrix h v := by
    ext U J
    obtain ⟨f, hf, hroot⟩ := he U
    have hf' : f.toRingHom ∘ (root p ∘ t) = selectedValues v U := funext hroot
    change e U ((b.reindex (tupleSubsetEquiv h) J).val) = _
    rw [Basis.reindex_apply, hf]
    change f.toRingHom (((b _).val : p.SplittingField)) = _
    rw [hb, map_monomialSymmValue, hf']
    rfl
  have hS : (Matrix.of fun U J => ev U (S J)) = schurMatrix h v := by
    ext U J
    obtain ⟨f, hf, hroot⟩ := he U
    have hf' : f.toRingHom ∘ (root p ∘ t) = selectedValues v U := funext hroot
    change e U ((s.reindex (tupleSubsetEquiv h) J).val) = _
    rw [Basis.reindex_apply, hf]
    change f.toRingHom (((s _).val : p.SplittingField)) = _
    rw [hs, map_schurValue, hf']
    rfl
  have hv : Function.Injective v := j.injective.comp ((distinct p).comp g.injective)
  have hmain := evaluationByMinors (by omega) h B S ev v hv hS
  rw [hB] at hmain
  exact ⟨hb, hs, hB, hS, he, hmain⟩

end RSF

import Artifact.Support.LinearAlgebra.RealInterpolation
import Artifact.Support.Combinatorics.Involution
import Artifact.Article.Bases.TupleInterpolation
import Artifact.Article.Fields.RootLabels

/-! # Conjugate symmetry, evaluation, and the exact scaled error identity -/

namespace RSF

open RSFBase RootSubsetFields Set Matrix Module
open scoped ComplexConjugate

variable {m k : ℕ}

/-- The row of any injective enumeration agrees with the row of the
corresponding subset, regardless of the order of the labels. -/
theorem tupleMonomialMatrix_embedding (h : k ≤ m) {v : Fin m → ℂ} (hv : Function.Injective v)
    (I : Fin k ↪ Fin m) (J : powersetCard (Fin m) k) :
    tupleMonomialMatrix h v I J = monomialMatrix h v (powersetCard.ofFinEmb k (Fin m) I) J := by
  rw [← tupleExtension_mul_monomialMatrix h hv, Matrix.mul_apply]
  simp only [tupleExtension_embedding hv, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Conjugating an evaluation row reverses its root labels. -/
theorem conj_monomialMatrix (h : k ≤ m) {v : Fin m → ℂ} (hv : Function.Injective v)
    (hc : ∀ i, conj (v i) = v i.rev) (T J : powersetCard (Fin m) k) :
    conj (monomialMatrix h v T J) =
      monomialMatrix h v (powersetCard.map k Fin.revPerm.toEmbedding T) J := by
  let t := powersetCard.ofFinEmbEquiv.symm T
  let I := t.toEmbedding.trans Fin.revPerm.toEmbedding
  have ht : Finset.univ.map t.toEmbedding = T.val :=
    congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply T)
  have hI : powersetCard.ofFinEmb k (Fin m) I =
      powersetCard.map k Fin.revPerm.toEmbedding T := by
    apply Subtype.ext
    change Finset.univ.map (t.toEmbedding.trans Fin.revPerm.toEmbedding) =
      T.val.map Fin.revPerm.toEmbedding
    rw [← Finset.map_map, ht]
  have he : (starRingEnd ℂ) ∘ selectedValues v T = v ∘ I := funext fun a => hc (t a)
  rw [← hI, ← tupleMonomialMatrix_embedding h hv, monomialMatrix, tupleMonomialMatrix,
    Matrix.of_apply, Matrix.of_apply, map_monomialSymmValue, he]

/-- All interpolated coefficients are real precisely when every pair of
slots is conjugate, including the real condition at fixed slots. -/
theorem monomialMatrix_inverse_real_iff (h : k ≤ m) {v : Fin m → ℂ}
    (hv : Function.Injective v) (hc : ∀ i, conj (v i) = v i.rev)
    (y : powersetCard (Fin m) k → ℂ) :
    (∀ J, (((monomialMatrix h v)⁻¹ *ᵥ y) J).im = 0) ↔
      ∀ T, conj (y T) = y (powersetCard.map k Fin.revPerm.toEmbedding T) := by
  have hinv : Function.Involutive (Fin.revPerm : Equiv.Perm (Fin m)) :=
    fun i => Fin.rev_rev i
  exact inv_mulVec_real_iff_of_conj_rows _ (isUnit_det_monomialMatrix h hv) _
    (subset_map_involutive Fin.revPerm hinv k).surjective (conj_monomialMatrix h hv hc) y

/-- The exact discrepancy separates into the scaled evaluations of the
coefficient discrepancy and of the added perturbation. -/
theorem monomialMatrix_decode_error (h : k ≤ m) {v : Fin m → ℂ} (hv : Function.Injective v)
    (Δ : ℝ) (hΔ : 0 < Δ) (y μ η : powersetCard (Fin m) k → ℂ)
    (T : powersetCard (Fin m) k) :
    let M := monomialMatrix h v
    let d := μ - (Δ : ℂ) • (M⁻¹ *ᵥ y)
    (M *ᵥ (μ + η)) T / Δ - y T = (M *ᵥ d) T / Δ + (M *ᵥ η) T / Δ := by
  intro M d
  have he := mulVec_scaled_error M (Complex.ofReal_ne_zero.mpr hΔ.ne') (M⁻¹ *ᵥ y) μ η T
  rw [mulVec_mulVec, mul_nonsing_inv M (isUnit_det_monomialMatrix h hv), one_mulVec] at he
  exact he

/-- The monomial matrix evaluates the actual integer coordinates of the
coefficient order. The resulting slot vectors preserve sums and products. -/
theorem trinomial_slot_evaluation (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (T : Finset (Roots (trinomial m))) (t : Fin k ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T) (g : Fin m ≃ Roots (trinomial m))
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    let A := coefficientRing (root p) T
    let v := j ∘ root p ∘ g
    ∃ (B : Basis (powersetCard (Fin m) k) ℤ A)
      (e : powersetCard (Fin m) k ≃ (rootField p T →ₐ[ℚ] ℂ)),
      let E := fun x : A => monomialMatrix h v *ᵥ fun J => (B.repr x J : ℂ)
      (∀ J, ((B J).val : p.SplittingField) =
        monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) (root p ∘ t)) ∧
      (∀ x U, E x U = e U x.val) ∧
      (∀ x y, E (x + y) = E x + E y ∧ E (x * y) = E x * E y) := by
  intro p A v
  obtain ⟨b, _, e, hb, _, hM, _⟩ := trinomial_evaluationByMinors hm hev h T t ht g j
  let B := b.reindex (tupleSubsetEquiv h)
  let f := fun U => (e U).toRingHom.comp A.val.toRingHom
  refine ⟨B, e, ?_⟩
  intro E
  have he (x : A) : E x = fun U => f U x := by
    change monomialMatrix h v *ᵥ (fun J => (B.repr x J : ℂ)) = _
    rw [← hM]
    exact mulVec_int_basis B f x
  refine ⟨fun J => ?_, fun x U => congrFun (he x) U, fun x y => ?_⟩
  · rw [show B J = _ from Basis.reindex_apply b (tupleSubsetEquiv h) J]
    exact hb _
  · rw [he, he, he, he]
    exact ⟨funext fun U => map_add (f U) x y, funext fun U => map_mul (f U) x y⟩

/-- Angular numbering supplies the conjugation hypothesis for the
trinomial family in every chosen complex embedding. -/
theorem trinomial_slot_real_iff (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    ∃ g : Fin m ≃ Roots p, let v := j ∘ root p ∘ g
      (∀ i, sectorCenter m (v i) = indexedCenter i) ∧
      ∀ y : powersetCard (Fin m) k → ℂ,
        (∀ J, (((monomialMatrix h v)⁻¹ *ᵥ y) J).im = 0) ↔
          ∀ T, conj (y T) = y (powersetCard.map k Fin.revPerm.toEmbedding T) := by
  intro p
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  have hv : Function.Injective (j ∘ root p ∘ g) := j.injective.comp ((distinct p).comp g.injective)
  exact ⟨g, fun i => (hg i).2, monomialMatrix_inverse_real_iff h hv (fun i => (hg i).1)⟩

end RSF

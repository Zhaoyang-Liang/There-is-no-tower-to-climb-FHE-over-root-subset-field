import Artifact.Support.LinearAlgebra.PeriodicTransform
import Artifact.Support.LinearAlgebra.RealInterpolation
import Artifact.Article.Bases.IntegralEvaluation
import Artifact.Article.Bases.TupleInterpolation

/-! # Ideal periodic recovery in the two integral coordinate systems -/

namespace RSF

open RSFBase RootSubsetFields Set Matrix Module
open scoped Real

variable {m k : ℕ}

/-- In monomial coordinates a lift only has to be congruent to the original
vector. The recovered vector is expressed in the Schur basis. -/
theorem idealBootstrap_coordinates (h : k ≤ m) {α : Fin m → ℂ} (hα : Function.Injective α)
    (R : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℤ)
    (hR : monomialMatrix h α = schurMatrix h α * R.map (algebraMap ℤ ℂ))
    (D : Set (powersetCard (Fin m) k)) {q : ℤ} (hq : q ≠ 0)
    {J : ℝ} (hJ : 0 ≤ J) (t : ℝ) (v w : powersetCard (Fin m) k → ℤ)
    (hw : ∀ i, q ∣ w i - v i) :
    let S := schurMatrix h α
    let M := monomialMatrix h α
    let x := normalizedPhase R q v
    idealRefresh S D J t (normalizedEvaluation M q w) =
        (t : ℂ) • D.indicator (S *ᵥ fun i => (scaledSin (x i) : ℂ)) ∧
      (t : ℂ) • D.indicator (S *ᵥ fun i => (x i : ℂ)) =
        D.indicator (fun i => (M *ᵥ fun j => (v j : ℂ)) i / ((q / t : ℝ) : ℂ)) ∧
      ∀ i, |scaledSin (x i) - x i| ≤ (2 * π) ^ 2 * |x i| ^ 3 / 6 := by
  intro S M x
  have hS : IsUnit S.det := by
    have hM := isUnit_det_monomialMatrix h hα
    rw [hR, det_mul] at hM
    exact isUnit_of_mul_isUnit_left hM
  exact ⟨idealRefresh_of_dvd_sub S M R hR hS D hq hJ t v w hw,
    normalizedEvaluation_target S M R hR D q t v, fun i => abs_scaledSin_sub_le (x i)⟩

/-- For the actual coefficient order and its enumerated embeddings, divisibility
in the ring supplies the coordinate congruences. The original element itself
is the target, evaluated at the decoding scale q/t. -/
theorem trinomial_idealBootstrap (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (T : Finset (Roots (trinomial m))) (a : Fin k ↪ Roots (trinomial m))
    (ha : Finset.univ.map a = T) (g : Fin m ≃ Roots (trinomial m))
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    let A := coefficientRing (root p) T
    let α := j ∘ root p ∘ g
    let S := schurMatrix h α
    let M := monomialMatrix h α
    ∃ (B C : Basis (powersetCard (Fin m) k) ℤ A)
      (e : powersetCard (Fin m) k ≃ (rootField p T →ₐ[ℚ] ℂ)),
      let R := C.toMatrix B
      (Matrix.of fun U i => e U (B i).val) = M ∧
      (Matrix.of fun U i => e U (C i).val) = S ∧
      M = S * R.map (algebraMap ℤ ℂ) ∧
      (∀ v : A, R *ᵥ B.repr v = C.repr v) ∧
      ∀ (D : Set (powersetCard (Fin m) k)) (q : ℤ), q ≠ 0 → ∀ J : ℝ, 0 ≤ J →
        ∀ (t : ℝ) (v w : A), (q : A) ∣ w - v →
        let x := fun i => (C.repr v i : ℝ) / q
        idealRefresh S D J t (fun U => e U w.val / q) =
            (t : ℂ) • D.indicator (S *ᵥ fun i => (scaledSin (x i) : ℂ)) ∧
          (t : ℂ) • D.indicator (S *ᵥ fun i => (x i : ℂ)) =
            D.indicator (fun U => e U v.val / ((q / t : ℝ) : ℂ)) ∧
          ∀ i, |scaledSin (x i) - x i| ≤ (2 * π) ^ 2 * |x i| ^ 3 / 6 := by
  intro p A α S M
  obtain ⟨b, c, e, _, _, hB, hC, _, _, hR, _⟩ :=
    trinomial_evaluationByMinors hm hev h T a ha g j
  let B := b.reindex (tupleSubsetEquiv h)
  let C := c.reindex (tupleSubsetEquiv h)
  refine ⟨B, C, e, hB, hC, hR, Basis.toMatrix_mulVec_repr B C, ?_⟩
  intro D q hq J hJ t v w hw x
  have hα : Function.Injective α := j.injective.comp ((distinct p).comp g.injective)
  have hd (i) : q ∣ B.repr w i - B.repr v i := by
    obtain ⟨u, hu⟩ := hw
    refine ⟨B.repr u i, ?_⟩
    rw [← Finsupp.sub_apply, ← map_sub, hu, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply,
      smul_eq_mul]
  have he (u : A) : M *ᵥ (fun i => (B.repr u i : ℂ)) = fun U => e U u.val := by
    let f := fun U => (e U).toRingHom.comp A.val.toRingHom
    change monomialMatrix h α *ᵥ _ = _
    rw [← hB]
    exact mulVec_int_basis B f u
  have hx : normalizedPhase (C.toMatrix B) q (B.repr v) = x := by
    unfold normalizedPhase
    rw [Basis.toMatrix_mulVec_repr B C]
  have hl := idealBootstrap_coordinates h hα (C.toMatrix B) hR D hq hJ t
    (B.repr v) (B.repr w) hd
  dsimp only at hl
  unfold normalizedEvaluation at hl
  rw [hx, he v, he w] at hl
  exact hl

end RSF

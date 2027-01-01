import Artifact.Support.Analysis.RoundTiesToEven
import Artifact.Article.Encoding.SlotArithmetic
import Artifact.Article.Encoding.SlotRounding

/-! # Scaled interpolation with nearest-integer rounding -/

namespace RSF

open RSFBase RootSubsetFields Set Matrix Module
open scoped ComplexConjugate

section Rounding

variable {m k : ℕ} (h : k ≤ m) (hk : 1 ≤ k) {v : Fin m → ℂ}
    (hv : Function.Injective v) (hc : ∀ i, conj (v i) = v i.rev)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (Δ : ℝ) (hΔ : 0 < Δ)
    (y : powersetCard (Fin m) k → ℂ)
    (hy : ∀ T, conj (y T) = y (powersetCard.map k Fin.revPerm.toEmbedding T))

include hk hv hc hr hΔ hy

/-- A componentwise nearest-integer rule yields the exact scaled error
identity and the uniform bound on its rounding term for every slot. -/
theorem slot_arithmetic_of_rounding (r : ℝ → ℤ) (hrnd : ∀ x, |x - r x| ≤ 1 / 2)
    (η : powersetCard (Fin m) k → ℂ) (T : powersetCard (Fin m) k) :
    let M := monomialMatrix h v
    let u := M⁻¹ *ᵥ y
    let μ := fun J => (r (Δ * (u J).re) : ℂ)
    let d := μ - (Δ : ℂ) • u
    (∀ J, ‖d J‖ ≤ 1 / 2) ∧
    (M *ᵥ (μ + η)) T / Δ - y T = (M *ᵥ d) T / Δ + (M *ᵥ η) T / Δ ∧
    ‖(M *ᵥ d) T‖ / Δ ≤
      (2 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (m.choose k : ℝ) / Δ := by
  intro M u μ d
  have hreal := (monomialMatrix_inverse_real_iff h hv hc y).mpr hy
  have hd (J) : ‖d J‖ ≤ 1 / 2 := norm_sub_scaled_real_le_half r hrnd Δ (hreal J)
  exact ⟨hd, monomialMatrix_decode_error h hv Δ hΔ y μ η T,
    slot_rounding_div_le h hk hr d hd T hΔ⟩

/-- In any integer basis, assemble the rounded coefficients into an element
and evaluate the perturbed element in the same basis. Ties are resolved by
the parity of the adjacent integers, also for negative coordinates. -/
theorem slot_arithmetic_roundTiesToEven {R : Type*} [CommRing R]
    (B : Basis (powersetCard (Fin m) k) ℤ R) (η : R) (T : powersetCard (Fin m) k) :
    let M := monomialMatrix h v
    let u := M⁻¹ *ᵥ y
    let μ := B.equivFun.symm (fun J => roundTiesToEven (Δ * (u J).re))
    let z := fun x : R => fun J => (B.repr x J : ℂ)
    let d := z μ - (Δ : ℂ) • u
    (∀ J, ‖d J‖ ≤ 1 / 2) ∧
    (M *ᵥ z (μ + η)) T / Δ - y T = (M *ᵥ d) T / Δ + (M *ᵥ z η) T / Δ ∧
    ‖(M *ᵥ d) T‖ / Δ ≤
      (2 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (m.choose k : ℝ) / Δ := by
  intro M u μ z d
  have hz : z μ = fun J => (roundTiesToEven (Δ * (u J).re) : ℂ) := by
    funext J
    change (B.equivFun (B.equivFun.symm _) J : ℂ) = _
    rw [LinearEquiv.apply_symm_apply]
  have hadd : z (μ + η) = z μ + z η := by
    funext J
    simp [z]
  dsimp only [d]
  rw [hadd, hz]
  exact slot_arithmetic_of_rounding h hk hv hc hr Δ hΔ y hy roundTiesToEven
    abs_sub_roundTiesToEven (z η) T

end Rounding

/-- Slot arithmetic for the trinomial order in the angular labelling. The
same integral monomial basis realizes the evaluation homomorphisms, the
real interpolation criterion, and the error formula at every coordinate. -/
theorem trinomial_slot_arithmetic {m k : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (h : k ≤ m) (hk : 1 ≤ k)
    (T : Finset (Roots (trinomial m))) (t : Fin k ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T) (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let p := trinomial m
    let A := coefficientRing (root p) T
    ∃ (g : Fin m ≃ Roots p) (B : Basis (powersetCard (Fin m) k) ℤ A)
      (e : powersetCard (Fin m) k ≃ (rootField p T →ₐ[ℚ] ℂ)),
      let v := j ∘ root p ∘ g
      let M := monomialMatrix h v
      let z := fun x : A => fun J => (B.repr x J : ℂ)
      let E := fun x : A => M *ᵥ z x
      (∀ i, sectorCenter m (v i) = indexedCenter i ∧ conj (v i) = v i.rev) ∧
      (∀ J, ((B J).val : p.SplittingField) =
        monomialSymmValue (fun i => ((tupleSubsetEquiv h).symm J i).val) (root p ∘ t)) ∧
      (∀ x U, E x U = e U x.val) ∧
      (∀ x y, E (x + y) = E x + E y ∧ E (x * y) = E x * E y) ∧
      (∀ y, (∀ J, ((M⁻¹ *ᵥ y) J).im = 0) ↔
        ∀ U, conj (y U) = y (powersetCard.map k Fin.revPerm.toEmbedding U)) ∧
      ∀ (Δ : ℝ), 0 < Δ → ∀ y : powersetCard (Fin m) k → ℂ,
        (∀ U, conj (y U) = y (powersetCard.map k Fin.revPerm.toEmbedding U)) →
        ∀ (η : A) (U : powersetCard (Fin m) k),
          let u := M⁻¹ *ᵥ y
          let μ := B.equivFun.symm (fun J => roundTiesToEven (Δ * (u J).re))
          let d := z μ - (Δ : ℂ) • u
          (∀ J, ‖d J‖ ≤ 1 / 2) ∧
          E (μ + η) U / Δ - y U = (M *ᵥ d) U / Δ + E η U / Δ ∧
          ‖(M *ᵥ d) U‖ / Δ ≤
            (2 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (m.choose k : ℝ) / Δ := by
  intro p A
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  obtain ⟨B, e, hB, he, hop⟩ := trinomial_slot_evaluation hm hev h T t ht g j
  refine ⟨g, B, e, ?_⟩
  intro v M z E
  have hv : Function.Injective v := j.injective.comp ((distinct p).comp g.injective)
  have hc : ∀ i, conj (v i) = v i.rev := fun i => (hg i).1
  have hr : ∀ i, v i ^ m - v i + 2 = 0 :=
    fun i => complexRoot_equation (rootsEquivVia p j (g i))
  exact ⟨fun i => ⟨(hg i).2, hc i⟩, hB, he, hop,
    monomialMatrix_inverse_real_iff h hv hc,
    fun Δ hΔ y hy => slot_arithmetic_roundTiesToEven h hk hv hc hr Δ hΔ y hy B⟩

end RSF

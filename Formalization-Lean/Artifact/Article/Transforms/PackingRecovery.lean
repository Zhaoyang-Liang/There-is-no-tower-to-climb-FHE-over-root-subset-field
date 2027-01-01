import Artifact.Article.Transforms.SlotPacking
import Artifact.Article.Bases.VandermondeNorms
import Artifact.Support.LinearAlgebra.SignedRecovery

/-! # Signed packing and exact sine recovery for triples of roots -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Matrix Set
open scoped ComplexConjugate

variable {m k : ℕ} {α : Fin m → ℂ}

theorem normalizedV_compound_mul_inv (hm : 2 ≤ m) (hα : Function.Injective α) (k : ℕ) :
    let V := (Real.sqrt m : ℂ)⁻¹ • vandermonde α
    compound k V * compound k V⁻¹ = 1 := by
  dsimp only
  rw [← compound_mul, normalizedV_mul_inv hm hα, compound, Matrix.toLin_one,
    exteriorPower.map_id, LinearMap.toMatrix_id]

theorem normalizedV_compound_schur (h : k ≤ m) (hα : Function.Injective α) :
    compound k ((Real.sqrt m : ℂ)⁻¹ • vandermonde α) =
      diagonal (schurDelta k (Real.sqrt m)⁻¹ α) * schurMatrix h α := by
  rw [schurDelta_diagonal, Complex.ofReal_inv, rowFactors_mul_schur h _ hα]

/-- The forward transform, taking its real and imaginary Schur coefficients
separately before constructing the two signed inputs. -/
def triplePackedInputs (hm : 3 ≤ m) (α : Fin m → ℂ) (J : ℝ)
    (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ) :
    (powersetCard (Fin m) 3 → ℂ) × (powersetCard (Fin m) 3 → ℂ) :=
  let V := (Real.sqrt m : ℂ)⁻¹ • vandermonde α
  let z := compound 3 V⁻¹ *ᵥ (fun i => ((x i + h i : ℝ) : ℂ))
  let S := schurMatrix hm α
  let p := S *ᵥ (fun i => ((z i).re : ℂ))
  let q := S *ᵥ (fun i => ((z i).im : ℂ))
  let δ := schurDelta 3 (Real.sqrt m)⁻¹ α
  let w := slotPackingSign m 3
  (signedFirst (J + 2) w δ p q, signedSecond (J + 2) w δ p q)

/-- The two real coefficient vectors obtained by exact exponentiation,
diagonal weighting and inverse Schur interpolation. -/
def tripleRecoveryCoefficients (hm : 3 ≤ m) (α : Fin m → ℂ) (J : ℝ)
    (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ) :
    (powersetCard (Fin m) 3 → ℂ) × (powersetCard (Fin m) 3 → ℂ) :=
  let y := triplePackedInputs hm α J x h
  let a := signedExp (J + 2) y.1
  let b := signedExp (J + 2) y.2
  let S := schurMatrix hm α
  let δ := schurDelta 3 (Real.sqrt m)⁻¹ α
  (S⁻¹ *ᵥ recoveryZero δ a b, S⁻¹ *ᵥ recoveryOne (slotPackingSign m 3) δ a b)

/-- For a lexicographic representative T, the two branches carry the
independent real inputs at T and its mate with the prescribed signs. -/
theorem triplePackedInputs_pair (hm : 3 ≤ m) (hev : Even m) (hα : Function.Injective α)
    (hc : ∀ i, conj (α i) = α i.rev) {J : ℝ} (hJ : 0 ≤ J)
    (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ)
    (T : powersetCard (Fin m) 3) (hT : T ∈ slotReps (Equiv.refl (Fin m)) Fin.revPerm 3) :
    let c := subsetConjugation 3 (Fin.revPerm : Equiv.Perm (Fin m))
    let y := triplePackedInputs hm α J x h
    let ξ := fun i => (((x i + h i) / (J + 2) : ℝ) : ℂ)
    (y.1 T, y.1 (c T)) = (Complex.I * ξ T, -Complex.I * ξ T) ∧
    (y.2 T, y.2 (c T)) = (Complex.I * ξ (c T), -Complex.I * ξ (c T)) := by
  intro c y ξ
  let V := (Real.sqrt m : ℂ)⁻¹ • vandermonde α
  let z := compound 3 V⁻¹ *ᵥ (fun i => ((x i + h i : ℝ) : ℂ))
  let S := schurMatrix hm α
  let δ := schurDelta 3 (Real.sqrt m)⁻¹ α
  let p := S *ᵥ (fun i => ((z i).re : ℂ))
  let q := S *ᵥ (fun i => ((z i).im : ℂ))
  have hp : ConjVector c p := conjVector_mulVec_real S (conj_schurMatrix hm hc) _
  have hq : ConjVector c q := conjVector_mulVec_real S (conj_schurMatrix hm hc) _
  have hδ : AntiConjVector c δ := schurDelta_triple_conj hc _
  have hi : slotPackingSign m 3 T = Complex.I := by
    rcases slotPackingSign_odd hev (by decide : Odd 3) T with h | h
    · exact h.2
    · exact (h.1 hT).elim
  have hD : J + 2 ≠ 0 := by positivity
  refine signed_pair hD hδ (slotPackingSign_conj m 3) hp hq
    (fun i => (x i + h i) / (J + 2)) ?_ T hi
  intro i
  have he : p + Complex.I • q = S *ᵥ z := by
    obtain ⟨_, _, h₁, h₂⟩ := schur_conjugate_split hm hc z
    exact (congrArg₂ (fun u v => u + Complex.I • v) h₁ h₂).symm.trans
      (split_reconstruct c (S *ᵥ z))
  have hz : diagonal δ *ᵥ (p + Complex.I • q) = (fun i => ((x i + h i : ℝ) : ℂ)) := by
    rw [he, mulVec_mulVec, show diagonal δ * S = compound 3 V from
      (normalizedV_compound_schur hm hα).symm]
    unfold z
    rw [mulVec_mulVec, show compound 3 V * compound 3 V⁻¹ = 1 from
      normalizedV_compound_mul_inv (by omega) hα 3, one_mulVec]
  rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hD]
  have hi := congrFun hz i
  rw [mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  exact hi

/-- Exact packing and recovery. The second equality gives the real-only
implementation of the last layer without evaluating the imaginary output. -/
theorem packing_and_recovery (hm : 3 ≤ m) (hev : Even m) (hα : Function.Injective α)
    (hc : ∀ i, conj (α i) = α i.rev) {J : ℝ} (hJ : 0 ≤ J)
    (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ) :
    let b := tripleRecoveryCoefficients hm α J x h
    let W := compound 3 ((Real.sqrt m : ℂ)⁻¹ • vandermonde α)
    (∀ i, (b.1 i).im = 0) ∧ (∀ i, (b.2 i).im = 0) ∧
      ∀ i, ((W *ᵥ (b.1 + Complex.I • b.2)) i).re = scaledSin (x i) ∧
        (W.map Complex.re *ᵥ (fun j => (b.1 j).re)) i -
        (W.map Complex.im *ᵥ (fun j => (b.2 j).re)) i = scaledSin (x i) := by
  have hi := subsetConjugation_involutive 3 (Fin.revPerm : Equiv.Perm (Fin m))
    (fun i => Fin.rev_rev i)
  have hsg (T : powersetCard (Fin m) 3) :
      slotPackingSign m 3 T = Complex.I ∨ slotPackingSign m 3 T = -Complex.I :=
    (slotPackingSign_odd hev (by decide : Odd 3) T).imp And.right And.right
  have hr : (Real.sqrt m)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  exact signed_matrix_recovery hi (slotPackingSign_conj m 3) hsg (schurDelta_triple_conj hc _)
    (schurDelta_ne_zero hα hr) (schurMatrix hm α) _ _ (isUnit_det_schurMatrix hm hα)
    (conj_schurMatrix hm hc) (normalizedV_compound_schur hm hα)
    (normalizedV_compound_mul_inv (by omega) hα 3) (D := J + 2) (by positivity) x h

/-- For the trinomial, the required ordering and conjugation identities
are furnished by the angular enumeration in any complex embedding. -/
theorem trinomial_packing_and_recovery (hm : 3 ≤ m) (hev : Even m)
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    ∃ g : Fin m ≃ Roots (trinomial m),
      let α := j ∘ root (trinomial m) ∘ g
      (∀ i, sectorCenter m (α i) = indexedCenter i) ∧
      ∀ (J : ℝ), 0 ≤ J → ∀ (x : powersetCard (Fin m) 3 → ℝ)
        (h : powersetCard (Fin m) 3 → ℤ),
      let b := tripleRecoveryCoefficients hm α J x h
      let W := compound 3 ((Real.sqrt m : ℂ)⁻¹ • vandermonde α)
      (∀ i, (b.1 i).im = 0) ∧ (∀ i, (b.2 i).im = 0) ∧
        ∀ i, ((W *ᵥ (b.1 + Complex.I • b.2)) i).re = scaledSin (x i) ∧
          (W.map Complex.re *ᵥ (fun l => (b.1 l).re)) i -
          (W.map Complex.im *ᵥ (fun l => (b.2 l).re)) i = scaledSin (x i) := by
  obtain ⟨g, hg⟩ := splittingFieldLabels (by omega) hev j
  refine ⟨g, (fun i => (hg i).2), ?_⟩
  intro J hJ x h
  exact packing_and_recovery hm hev
    (j.injective.comp ((distinct (trinomial m)).comp g.injective)) (fun i => (hg i).1) hJ x h

end RSF

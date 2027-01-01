import Artifact.Support.RootSubsetFields.PackedNeighborWeights
import Artifact.Support.Analysis.RoundTiesToEven
import Artifact.Article.Encoding.SlotArithmetic

/-! # The scaled weight encoder with the monomial evaluation matrix -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Matrix Set Module Polynomial
open scoped ComplexConjugate

variable {m k : ℕ} {R : Type*} [CommRing R] (h : k ≤ m) (v : Fin m → ℂ)
  (B : Basis (powersetCard (Fin m) k) ℤ R) (Δ : ℝ)
  (A : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) ℂ)

/-- Scale real interpolation coordinates and round ties to even in the given order. -/
def ntEncode (y : powersetCard (Fin m) k → ℂ) : R :=
  B.equivFun.symm fun J => roundTiesToEven (Δ * (((monomialMatrix h v)⁻¹ *ᵥ y) J).re)

/-- The signed coefficient difference, evaluated in one slot and rescaled. -/
def ntEncodeResidual (y : powersetCard (Fin m) k → ℂ) (T : powersetCard (Fin m) k) : ℂ :=
  let M := monomialMatrix h v
  let u := M⁻¹ *ᵥ y
  (M *ᵥ (fun J => (roundTiesToEven (Δ * (u J).re) : ℂ) - (Δ : ℂ) * u J)) T / Δ

theorem ntEncode_eval (hv : Function.Injective v) (hΔ : 0 < Δ)
    (T : powersetCard (Fin m) k) (ev : R →+* ℂ)
    (he : ∀ x : R, (monomialMatrix h v *ᵥ fun J => (B.repr x J : ℂ)) T = ev x)
    (y : powersetCard (Fin m) k → ℂ) :
    ev (ntEncode h v B Δ y) / Δ - y T = ntEncodeResidual h v Δ y T := by
  let μ := fun J => (roundTiesToEven (Δ * (((monomialMatrix h v)⁻¹ *ᵥ y) J).re) : ℂ)
  have hz : (fun J => (B.repr (ntEncode h v B Δ y) J : ℂ)) = μ := by
    funext J
    change (B.equivFun (B.equivFun.symm _) J : ℂ) = _
    rw [LinearEquiv.apply_symm_apply]
  rw [← he, hz]
  have ht := monomialMatrix_decode_error h hv Δ hΔ y μ 0 T
  simp only [add_zero, mulVec_zero, Pi.zero_apply, zero_div] at ht
  exact ht

/-- Before rounding, both the diagonal and each coefficient vector have
real monomial coordinates, including at self-conjugate subsets. -/
theorem ntWeights_real (hv : Function.Injective v) (hc : ∀ i, conj (v i) = v i.rev)
    (hA : ConjMatrix (subsetConjugation k Fin.revPerm) A) :
    let M := monomialMatrix h v
    let C := neighborWeightCoeffs (Fintype.card_fin m) v A
    (∀ J, ((M⁻¹ *ᵥ fun T => A T T) J).im = 0) ∧
      ∀ a b J, ((M⁻¹ *ᵥ fun T => C T a b) J).im = 0 := by
  intro M C
  exact ⟨(monomialMatrix_inverse_real_iff h hv hc _).mpr (fun T => hA T T),
    fun a b => (monomialMatrix_inverse_real_iff h hv hc _).mpr
      (conjVector_neighborWeightCoeffs (Fintype.card_fin m) v A hv Fin.revPerm hc hA a b)⟩

/-- NTWeights returns the encoded diagonal and one encoded polynomial in u and v. -/
def ntWeights (g q : R[X]) : R × TwoRoot.Quotient g q :=
  packedNeighborWeights (Fintype.card_fin m) v A (ntEncode h v B Δ) g q

/-- In any row, the discrepancy at an edge is the bivariate evaluation of the
individual encoder discrepancies. The same comparison holds on the diagonal. -/
theorem ntWeights_eval (hv : Function.Injective v) (hΔ : 0 < Δ)
    (g q : R[X]) (T : powersetCard (Fin m) k) (p : NeighborPair T)
    (ev : R →+* ℂ) (grid : TwoRoot.Quotient g q →+* ℂ)
    (he : ∀ x : R, (monomialMatrix h v *ᵥ fun J => (B.repr x J : ℂ)) T = ev x)
    (hr : ∀ x : R, grid (algebraMap R (TwoRoot.Quotient g q) x) = ev x)
    (hu : grid (TwoRoot.generator g q false) = v p.1)
    (hw : grid (TwoRoot.generator g q true) = v p.2) :
    let W := ntWeights h v B Δ A g q
    let C := neighborWeightCoeffs (Fintype.card_fin m) v A
    ev W.1 / Δ - A T T = ntEncodeResidual h v Δ (fun U => A U U) T ∧
    grid W.2 / Δ - A T (neighborSubset T p) = gridValue
      (Matrix.of fun a b => ntEncodeResidual h v Δ (fun U => C U a b) T) (v p.1) (v p.2) := by
  refine ⟨ntEncode_eval h v B Δ hv hΔ T ev he (fun U => A U U), ?_⟩
  have hs := packedNeighborWeights_sub (Fintype.card_fin m) v A (ntEncode h v B Δ)
    g q hv T p ev grid hr hu hw Δ
  refine hs.trans ?_
  apply congrArg (fun M => gridValue M (v p.1) (v p.2))
  exact Matrix.ext fun a b =>
    ntEncode_eval h v B Δ hv hΔ T ev he (fun U => neighborWeightCoeffs (Fintype.card_fin m) v A U a b)

end RSF

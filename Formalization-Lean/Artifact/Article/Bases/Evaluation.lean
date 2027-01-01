import Artifact.Support.LinearAlgebra.ChangeBasis
import Artifact.Article.Bases.SchurMatrix
import Mathlib.Analysis.Complex.Basic

/-! # The evaluation identities, conditional on the integral bases and their evaluations -/

noncomputable section
namespace RSF
open RSFBase Set Matrix Module

/-- The basis construction and the identification of the Schur evaluations
are explicit inputs. The change-of-basis matrix is over ℤ. -/
theorem evaluationByMinors {m k : ℕ} (hm : 0 < m) (h : k ≤ m)
    {M : Type*} [AddCommGroup M] (b s : Basis (powersetCard (Fin m) k) ℤ M)
    (ev : powersetCard (Fin m) k → M →ₗ[ℤ] ℂ) (v : Fin m → ℂ) (hv : Function.Injective v)
    (hs : (Matrix.of fun i j => ev i (s j)) = schurMatrix h v) :
    let R := s.toMatrix b
    let c := (Real.sqrt m : ℂ)⁻¹
    let V := c • vandermonde v
    let E := rowFactors k c v
    IsUnit R ∧
    (Matrix.of fun i j => ev i (b j)) = schurMatrix h v * R.map (algebraMap ℤ ℂ) ∧
    schurMatrix h v = E⁻¹ * compound k V ∧
    (schurMatrix h v)⁻¹ = compound k (V⁻¹) * E := by
  have hc : (Real.sqrt m : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne')
  refine ⟨RSFBase.changeBasis_isUnit b s, ?_, schurMatrix_eq h hc hv,
    schurMatrix_inv h hc hv⟩
  rw [RSFBase.evaluation_changeBasis b s ev, hs]

end RSF

import Artifact.Support.LinearAlgebra.CompoundNewton
import Artifact.Support.LinearAlgebra.AdditiveCompoundSupport
import Mathlib.Data.Complex.Basic

/-! # Third exterior power in three local layers -/

namespace RSF
open Matrix RSFBase Set

variable {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)

/-- Newton's identity and the row support bound for all powers of A. -/
theorem newton_triples :
    let P := fun j : ℕ => additiveCompound 3 (A ^ j)
    compound 3 A = (6 : ℂ)⁻¹ • (P 1 ^ 3 - (3 : ℂ) • (P 1 * P 2) + (2 : ℂ) • P 3) ∧
    ∀ (j : ℕ) (s : powersetCard (Fin m) 3),
      {t | s ≠ t ∧ P j s t ≠ 0}.ncard ≤ 3 * (m - 3) := by
  intro P
  refine ⟨?_, fun j s => additiveCompound_three_row_ncard (A ^ j) s⟩
  have he := compound_three_newton A
  simp only [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat] at he
  simp only [P, pow_one]
  rw [← he, inv_smul_smul₀ (by norm_num : (6 : ℂ) ≠ 0)]

/-- The second and third layers read the original vector as well as the last result. -/
theorem newton_triples_layers (x : powersetCard (Fin m) 3 → ℂ) :
    let P := fun j : ℕ => additiveCompound 3 (A ^ j)
    let z₁ := P 1 *ᵥ x
    let z₂ := P 1 *ᵥ z₁ - (3 : ℂ) • (P 2 *ᵥ x)
    (6 : ℂ)⁻¹ • (P 1 *ᵥ z₂ + (2 : ℂ) • (P 3 *ᵥ x)) = compound 3 A *ᵥ x := by
  rw [(newton_triples A).1]
  simp only [mulVec_sub, mulVec_smul, mulVec_mulVec, smul_mulVec, add_mulVec,
    sub_mulVec, pow_succ' _ 2, pow_two]

end RSF

import Artifact.Support.LinearAlgebra.RootCoordinates
import Artifact.Support.LinearAlgebra.RootParts
import Artifact.Support.LinearAlgebra.AdditiveCompoundWeights
import Artifact.Article.Fields.Trinomial
import Artifact.Article.Bases.SchurMatrix

/-! # Root and slot coordinates for the additive compound layers -/

noncomputable section
namespace RSF

open RSFBase Matrix
open scoped ComplexConjugate

variable {m k : ℕ}

/-- Multiplication by the residue class of t in the integral power basis. -/
def mulXTrinomial (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := mulXMatrix m (intTrinomial m)

theorem vandermonde_mulXTrinomial (hm : 2 ≤ m) {α : Fin m → ℂ}
    (hroot : ∀ i, α i ^ m - α i + 2 = 0) :
    vandermonde α * (mulXTrinomial m).map (algebraMap ℤ ℂ) = diagonal α * vandermonde α := by
  apply vandermonde_mulXMatrix _ _ (intTrinomial_monic hm) (intTrinomial_degree hm)
  intro i
  simpa [intTrinomial] using hroot i

/-- Conjugate by the power-basis evaluation before taking the additive compound.
This holds in particular for the third additive compound. -/
theorem schurMatrix_additiveCompound (h : k ≤ m) {c : ℂ} (hc : c ≠ 0)
    {α : Fin m → ℂ} (ha : Function.Injective α) (L : Matrix (Fin m) (Fin m) ℂ) :
    let W := vandermonde α
    let δ := fun T : Set.powersetCard (Fin m) k => c ^ k * (vandermonde (selectedValues α T)).det
    schurMatrix h α * additiveCompound k L =
      scaledAdditiveCompound δ (W * L * W⁻¹) * schurMatrix h α := by
  intro W δ
  have hW : IsUnit W.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha)
  have hL : W * L = W * L * W⁻¹ * W := (nonsing_inv_mul_cancel_right _ _ hW).symm
  exact additiveCompound_slot (δ := δ) hL (rowFactors_mul_schur h c ha)
    (fun T => mul_ne_zero (pow_ne_zero _ hc) (selected_vandermonde_ne_zero ha T))

/-- No restrictions on the rounded entries are needed. The commutator has
zero diagonal and the polynomial is diagonal, also for each real block. -/
theorem trinomial_root_support (hm : 2 ≤ m) {α : Fin m → ℂ}
    (ha : Function.Injective α) (hroot : ∀ i, α i ^ m - α i + 2 = 0)
    (hc : ∀ i, conj (α i) = α i.rev)
    (C : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ) :
    let W := vandermonde α
    let X := (mulXTrinomial m).map (algebraMap ℤ ℂ)
    let M := X * C - C * X
    let Z := powerCombination X z
    (∀ i, (W * M * W⁻¹) i i = 0) ∧ (W * Z * W⁻¹).IsDiag ∧
    (∀ i, (W * M.map (fun t => (t.re : ℂ)) * W⁻¹) i i = 0) ∧
    (W * Z.map (fun t => (t.re : ℂ)) * W⁻¹).IsDiag ∧
    (∀ i, (W * M.map (fun t => (t.im : ℂ)) * W⁻¹) i i = 0) ∧
    (W * Z.map (fun t => (t.im : ℂ)) * W⁻¹).IsDiag := by
  intro W X M Z
  have hW : IsUnit W.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha)
  have hX := vandermonde_mulXTrinomial hm hroot
  have hM := root_commutator_diag_zero hW hX C
  have hZ := root_powerCombination_isDiag ha hX z
  have hrows := vandermonde_conj_rows (α := α) Fin.revPerm hc
  obtain ⟨hMr, hMi⟩ := root_parts_diag_zero hW Fin.revPerm hrows M hM
  obtain ⟨hZr, hZi⟩ := root_parts_isDiag hW Fin.revPerm hrows Z hZ
  exact ⟨hM, hZ, hMr, hZr, hMi, hZi⟩

/-- With no rounding the two parts recover the scaled input operator exactly. -/
theorem trinomial_root_split_exact (hm : 2 ≤ m) {α : Fin m → ℂ}
    (ha : Function.Injective α) (hroot : ∀ i, α i ^ m - α i + 2 = 0)
    (L : Matrix (Fin m) (Fin m) ℂ) (r : ℂ) :
    let W := vandermonde α
    let X := (mulXTrinomial m).map (algebraMap ℤ ℂ)
    let A := W * L * W⁻¹
    let B := dividedOffDiagonal α A
    let d := W⁻¹ *ᵥ A.diag
    let C := r • (W⁻¹ * B * W)
    X * C - C * X + powerCombination X (r • d) = r • L :=
  root_split_exact ha (vandermonde_mulXTrinomial hm hroot) L r

end RSF

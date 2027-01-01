import Artifact.Support.NumberTheory.OrderUnitLog
import Artifact.Support.RootSubsetFields.Integrality
import Artifact.Article.Fields.Trinomial

/-! # Uniform unit bounds for the coefficient order of the trinomial -/

namespace RSF
open RSFBase RootSubsetFields Polynomial
open scoped Classical

variable {m : ℕ}

/-- The coefficient ring of any subset of the roots is an order. -/
theorem coefficientRing_isOrder_trinomial (hm : 2 ≤ m) (T : Finset (Roots (trinomial m))) :
    IsOrderIn (coefficientRing (root (trinomial m)) T) := by
  have aux (p : ℚ[X]) (hp : (intTrinomial m).map (algebraMap ℤ ℚ) = p)
      (U : Finset (Roots p)) : IsOrderIn (coefficientRing (root p) U) := by
    subst p
    exact coefficientRing_isOrder_of_monic (intTrinomial_monic hm) U
  exact aux _ (intTrinomial_map m) T

/-- Dirichlet covering for the actual coefficient order, allowing a proper
suborder of the full ring of integers. -/
theorem coefficientRing_exists_unit_log_approximation (hm : 2 ≤ m)
    (T : Finset (Roots (trinomial m))) :
    let K := rootField (trinomial m) T
    let _ : NumberField K := NumberField.mk
    let A := coefficientRing (root (trinomial m)) T
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x : (K →+* ℂ) → ℝ,
      (∀ σ, x (Complex.conjAe.toRingEquiv.toRingHom.comp σ) = x σ) →
      (∑ σ, x σ) = 0 → ∃ v : Aˣ, ∀ σ : K →+* ℂ,
        |Real.log ‖σ v.val.val‖ - x σ| ≤ ρ := by
  intro K inst A
  exact (coefficientRing_isOrder_trinomial hm T).exists_unit_log_approximation

/-- A product threshold for all complex embeddings, counting each pair of
nonreal embeddings twice. -/
theorem coefficientRing_exists_unit_norm_le (hm : 2 ≤ m)
    (T : Finset (Roots (trinomial m))) :
    let K := rootField (trinomial m) T
    let _ : NumberField K := NumberField.mk
    let A := coefficientRing (root (trinomial m)) T
    ∃ C : ℝ, 0 < C ∧ ∀ δ : (K →+* ℂ) → ℝ,
      (∀ σ, δ (Complex.conjAe.toRingEquiv.toRingHom.comp σ) = δ σ) →
      (∀ σ, 0 < δ σ) → C ≤ ∏ σ, δ σ →
        ∃ u : Aˣ, ∀ σ : K →+* ℂ, ‖σ u.val.val‖ ≤ δ σ := by
  intro K inst A
  exact (coefficientRing_isOrder_trinomial hm T).exists_unit_norm_le

end RSF

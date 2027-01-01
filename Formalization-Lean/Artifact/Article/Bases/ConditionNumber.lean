import Artifact.Article.Bases.ConditionComparison
import Artifact.Article.Bases.ConditionReindex
import Artifact.Article.Bases.TupleExtensionLower
import Artifact.Article.Bases.TupleExtensionUpper

/-! # Condition number of monomial evaluation on root subsets -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Matrix
open scoped Real Matrix.Norms.L2Operator

variable {m k : ℕ}

/-- Both constants depend on the tuple size only. -/
def conditionLower (k : ℕ) : ℝ :=
  Real.sqrt (tupleExtensionLower k) / conditionLowerFactor k

def conditionUpper (k : ℕ) : ℝ :=
  conditionUpperFactor k * Real.sqrt (tupleExtensionUpper k)

theorem conditionLowerFactor_pos (hk : 2 ≤ k) : 0 < conditionLowerFactor k := by
  have hk' : 0 < k := by omega
  have hf := Nat.factorial_pos k
  have hC := transformConstant_pos
  unfold conditionLowerFactor
  positivity

theorem conditionUpperFactor_pos (k : ℕ) : 0 < conditionUpperFactor k := by
  have hf := Nat.factorial_pos k
  have hC := transformConstant_pos
  unfold conditionUpperFactor
  positivity

theorem conditionConstants_pos (hk : 2 ≤ k) :
    0 < conditionLower k ∧ 0 < conditionUpper k :=
  ⟨div_pos (Real.sqrt_pos.mpr (tupleExtensionLower_pos hk)) (conditionLowerFactor_pos hk),
    mul_pos (conditionUpperFactor_pos k) (Real.sqrt_pos.mpr (tupleExtensionUpper_pos hk))⟩

theorem sqrt_pow_choose (m k : ℕ) :
    Real.sqrt ((m : ℝ) ^ k.choose 2) = (m : ℝ) ^ ((k.choose 2 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity)]
  congr 1
  ring

/-- Compare the growth rate with the condition number in sector order. -/
theorem condition_number_sector (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k) (h : k ≤ m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : ∀ i, sectorCenter m (v i) = indexedCenter i) :
    let κ := ‖monomialMatrix h v‖ * ‖(monomialMatrix h v)⁻¹‖
    conditionLower k * (m : ℝ) ^ ((k.choose 2 : ℝ) / 2) ≤ κ ∧
      κ ≤ conditionUpper k * (m : ℝ) ^ ((k.choose 2 : ℝ) / 2) := by
  intro κ
  obtain ⟨hl, hu⟩ := condition_compare_extension hm hev h v hr (sector_labeling_injective hv)
  have h₁ := Real.sqrt_le_sqrt (tupleExtension_norm_sq_lower hm hev hk h v hr hv)
  have h₂ := Real.sqrt_le_sqrt (tupleExtension_norm_sq_upper hm hev hk v hr hv)
  rw [Real.sqrt_mul (tupleExtensionLower_pos hk).le, sqrt_pow_choose,
    Real.sqrt_sq (norm_nonneg _)] at h₁
  rw [Real.sqrt_mul (tupleExtensionUpper_pos hk).le, sqrt_pow_choose,
    Real.sqrt_sq (norm_nonneg _)] at h₂
  constructor
  · rw [conditionLower, div_mul_eq_mul_div, div_le_iff₀ (conditionLowerFactor_pos hk),
      mul_comm κ]
    exact h₁.trans hl
  · rw [conditionUpper, mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left h₂ (conditionUpperFactor_pos k).le)

/-- Proposition 4 with explicit constants. It applies to an arbitrary
ordering of the distinct roots, including all even degrees with 2 ≤ k ≤ m. -/
theorem monomial_condition_number (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k) (h : k ≤ m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    let κ := ‖monomialMatrix h v‖ * ‖(monomialMatrix h v)⁻¹‖
    conditionLower k * (m : ℝ) ^ ((k.choose 2 : ℝ) / 2) ≤ κ ∧
      κ ≤ conditionUpper k * (m : ℝ) ^ ((k.choose 2 : ℝ) / 2) := by
  obtain ⟨σ, hσ⟩ := exists_sector_permutation hm hev v hr hv
  have H := condition_number_sector hm hev hk h (v ∘ σ) (fun i => hr (σ i)) hσ
  simpa only [monomialMatrix_condition_permute h v σ] using H

/-- Specializing to triples gives growth of order m^(3/2). -/
theorem monomial_condition_number_triples (hm : 3 ≤ m) (hev : Even m)
    (v : Fin m → ℂ) (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    let κ := ‖monomialMatrix hm v‖ * ‖(monomialMatrix hm v)⁻¹‖
    conditionLower 3 * (m : ℝ) ^ (3 / 2 : ℝ) ≤ κ ∧
      κ ≤ conditionUpper 3 * (m : ℝ) ^ (3 / 2 : ℝ) := by
  simpa only [show Nat.choose 3 2 = 3 by decide, Nat.cast_ofNat] using
    monomial_condition_number (by omega) hev (by decide) hm v hr hv

end RSF

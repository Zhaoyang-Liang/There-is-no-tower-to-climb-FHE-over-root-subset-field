import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # A product linking two evaluations and its shared error (L52, U32) -/

noncomputable section
namespace RSF
open scoped ComplexConjugate

def linkError (v Y P g β : ℂ) := v - Y * P / g - β

theorem inherited_error (v z Y P g β e₁ ep : ℂ) (hg : g ≠ 0)
    (hY : Y = z + e₁) (hP : P = g * (z + ep)) :
    v - (z ^ 2 + β) = z * (e₁ + ep) + e₁ * ep + linkError v Y P g β := by
  rw [linkError, hY, hP]
  field_simp
  ring

theorem combined_error (v z Y P g β e₁ ep e₂ : ℂ) (hg : g ≠ 0)
    (hY : Y = z + e₁) (hP : P = g * (z + ep)) :
    v + e₂ - (z ^ 2 + β) = z * (e₁ + ep) + e₁ * ep + linkError v Y P g β + e₂ := by
  rw [← inherited_error _ _ _ _ _ _ _ _ hg hY hP]
  ring

theorem inherited_bound (v z Y P g β e₁ ep : ℂ) (hg : g ≠ 0)
    (hY : Y = z + e₁) (hP : P = g * (z + ep))
    {ρ E₁ Ep : ℝ} (hz : ‖z‖ ≤ ρ) (h₁ : ‖e₁‖ ≤ E₁) (hp : ‖ep‖ ≤ Ep) :
    ‖v - (z ^ 2 + β)‖ ≤ ρ * (E₁ + Ep) + E₁ * Ep + ‖linkError v Y P g β‖ := by
  rw [inherited_error _ _ _ _ _ _ _ _ hg hY hP]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hz ((norm_add_le _ _).trans (add_le_add h₁ hp))
    (norm_nonneg _) ((norm_nonneg _).trans hz))
    (mul_le_mul h₁ hp (norm_nonneg _) ((norm_nonneg _).trans h₁))

theorem combined_bound (v z Y P g β e₁ ep e₂ : ℂ) (hg : g ≠ 0)
    (hY : Y = z + e₁) (hP : P = g * (z + ep))
    {ρ E₁ Ep : ℝ} (hz : ‖z‖ ≤ ρ) (h₁ : ‖e₁‖ ≤ E₁) (hp : ‖ep‖ ≤ Ep) :
    ‖v + e₂ - (z ^ 2 + β)‖ ≤ ρ * (E₁ + Ep) + E₁ * Ep + ‖linkError v Y P g β‖ + ‖e₂‖ := by
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (inherited_bound _ _ _ _ _ _ _ _ hg hY hP hz h₁ hp) le_rfl)

theorem shared_link (v z Y P g β e₁ : ℂ) (hY : Y = z + e₁) :
    v - (z ^ 2 + β) = 2 * z * e₁ + e₁ ^ 2 + Y * (P/g - Y) + linkError v Y P g β := by
  rw [linkError, hY]
  ring

theorem linked_input_bound (v z Y P g β e₁ ep : ℂ) (hg : g ≠ 0)
    (hY : Y = z + e₁) (hP : P = g * (z + ep))
    {ρ E₁ Ep : ℝ} (hz : ‖z‖ ≤ ρ) (h₁ : ‖e₁‖ ≤ E₁) (hp : ‖ep‖ ≤ Ep) :
    ‖g * v - g * (z ^ 2 + β)‖ ≤
      ‖g‖ * (ρ * (E₁ + Ep) + E₁ * Ep + ‖linkError v Y P g β‖) := by
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (inherited_bound _ _ _ _ _ _ _ _ hg hY hP hz h₁ hp)
    (norm_nonneg _)

theorem paired_remainder (v z Y P g β e₁ e₂ : ℂ) (hY : Y = z + e₁)
    (hz : ‖z‖ ≤ 0.3 * √2) (h₁ : ‖e₁‖ < 0.00081) (hd : ‖P/g - Y‖ < 1/2^20)
    (hl : ‖linkError v Y P g β‖ < 1/2^20) :
    ‖v + e₂ - (z ^ 2 + β) - (2*z*e₁ + e₂)‖ < 2.1 / 10^6 := by
  rw [add_sub_right_comm, shared_link _ _ _ _ _ _ _ hY]
  rw [show ∀ a b c d e : ℂ, a + b + c + d + e - (a + e) = b + c + d by intros; ring]
  have hY' : ‖Y‖ ≤ 0.451 := by
    rw [hY]
    have hs : √2 ≤ (1.5 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
    linarith [norm_add_le z e₁]
  refine lt_of_le_of_lt (b := 0.00081 ^ 2 + 0.451 * (1 / 2^20) + 1 / 2^20) ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hl.le)) ?_
  · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h₁.le 2
  · rw [norm_mul]; exact mul_le_mul hY' hd.le (norm_nonneg _) (by norm_num)
  · norm_num

theorem positive_inner (x y : ℂ) (hx : ‖x‖ < 0.4502) (hy : ‖y‖ < 0.8412)
    (h : 1.0100 < ‖x + y‖) : 0 < (x * conj y).re := by
  have he := Complex.normSq_add x y
  simp only [Complex.normSq_eq_norm_sq] at he
  linarith [pow_le_pow_left₀ (norm_nonneg _) hx.le 2, pow_le_pow_left₀ (norm_nonneg _) hy.le 2,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.0100) h.le 2]

end RSF

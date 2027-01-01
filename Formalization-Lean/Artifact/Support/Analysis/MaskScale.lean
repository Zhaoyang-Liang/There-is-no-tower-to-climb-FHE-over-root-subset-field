import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Explicit balancing of two radii in a product constraint -/

noncomputable section
namespace RSFBase

/-- The product has p active and q inactive coordinates. -/
def maskConstant (p q : ℕ) (C ε : ℝ) : ℝ :=
  (C / ε ^ p) ^ (q : ℝ)⁻¹

def maskRate (N q : ℕ) (Δ : ℝ) : ℝ :=
  Δ ^ (-(N : ℝ) / q)

variable {p q N : ℕ} {C ε Δ : ℝ}

theorem maskConstant_pos (p q : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    0 < maskConstant p q C ε := by
  unfold maskConstant
  positivity

theorem maskRate_pos (N q : ℕ) (hΔ : 0 < Δ) : 0 < maskRate N q Δ := by
  unfold maskRate
  positivity

theorem maskRate_pow (N : ℕ) (hq : q ≠ 0) (hΔ : 0 < Δ) :
    maskRate N q Δ ^ q = (Δ ^ N)⁻¹ := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [maskRate, ← Real.rpow_mul_natCast hΔ.le, div_mul_cancel₀ _ hq',
    Real.rpow_neg hΔ.le, Real.rpow_natCast]

/-- The displayed rate solves the product constraint with equality. -/
theorem mask_balance (hN : p + q = N) (hq : q ≠ 0)
    (hC : 0 < C) (hε : 0 < ε) (hΔ : 0 < Δ) :
    (Δ * ε) ^ p * (Δ * (maskConstant p q C ε * maskRate N q Δ)) ^ q = C := by
  rw [mul_pow, mul_pow, mul_pow, maskRate_pow N hq hΔ, maskConstant,
    Real.rpow_inv_natCast_pow (by positivity) hq, ← hN, pow_add]
  field_simp

theorem mask_balance_lower (hN : p + q = N) (hq : q ≠ 0)
    (hC : 0 < C) (hε : 0 < ε) (hΔ : 0 < Δ) {E : ℝ} (hE : 0 ≤ E)
    (h : C ≤ (Δ * ε) ^ p * (Δ * E) ^ q) :
    maskConstant p q C ε * maskRate N q Δ ≤ E := by
  have hle := (mask_balance hN hq hC hε hΔ).trans_le h
  have hh := (mul_le_mul_iff_right₀ (pow_pos (mul_pos hΔ hε) p)).mp hle
  have hp := mul_pos (maskConstant_pos p q hC hε) (maskRate_pos N q hΔ)
  exact (mul_le_mul_iff_right₀ hΔ).mp
    ((pow_le_pow_iff_left₀ (mul_pos hΔ hp).le (mul_nonneg hΔ.le hE) hq).mp hh)

end RSFBase

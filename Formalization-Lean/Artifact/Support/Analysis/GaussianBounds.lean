import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exact norm checks for a complex point with a common denominator -/

noncomputable section
namespace RSFBase.GaussianBounds
open scoped ComplexConjugate

def scaled (x : GaussianInt) (d : ℕ) : ℂ := (x : ℂ) / d

theorem norm_scaled (x : GaussianInt) (d : ℕ) : ‖scaled x d‖ = ‖(x : ℂ)‖ / d := by
  simp [scaled]

theorem scaled_star (x : GaussianInt) (d : ℕ) : scaled (star x) d = conj (scaled x d) := by
  simp [scaled]

theorem scaled_sub (x y : GaussianInt) (d : ℕ) :
    scaled (x - y) d = scaled x d - scaled y d := by
  rw [scaled, scaled, scaled, GaussianInt.toComplex_sub, sub_div]

theorem scaled_mul (x y : GaussianInt) (d e : ℕ) :
    scaled (x * y) (d * e) = scaled x d * scaled y e := by
  rw [scaled, scaled, scaled, GaussianInt.toComplex_mul, Nat.cast_mul, div_mul_div_comm]

theorem norm_scaled_le {x : GaussianInt} {d p q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (h : (q : ℤ)^2 * x.norm ≤ ((p : ℤ) * d)^2) :
    ‖scaled x d‖ ≤ (p : ℝ) / q := by
  have hr : (q : ℝ)^2 * (x.norm : ℝ) ≤ ((p : ℝ) * d)^2 := by exact_mod_cast h
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq, ← mul_pow] at hr
  rw [norm_scaled, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (q : ℝ)]
  exact le_of_sq_le_sq hr (by positivity)

theorem le_norm_scaled {x : GaussianInt} {d p q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (h : ((p : ℤ) * d)^2 ≤ (q : ℤ)^2 * x.norm) :
    (p : ℝ) / q ≤ ‖scaled x d‖ := by
  have hr : ((p : ℝ) * d)^2 ≤ (q : ℝ)^2 * (x.norm : ℝ) := by exact_mod_cast h
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq, ← mul_pow] at hr
  rw [norm_scaled, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (q : ℝ)]
  exact le_of_sq_le_sq hr (by positivity)

end RSFBase.GaussianBounds

import Artifact.Article.Bases.VandermondeNorms
import Artifact.Support.RootSubsetFields.Fields
import Artifact.Support.Polynomial.VandermondeDiscriminant

/-! # Uniform derivative ratios for all roots of the trinomial -/

namespace RSF
open RSFBase RootSubsetFields Polynomial

variable {m : ℕ}

/-- The upper counterpart of the interpolation denominator bound. -/
theorem root_derivative_upper (hm : 2 ≤ m) (hev : Even m) {z : ℂ} (hz : z ^ m - z + 2 = 0) :
    ‖(m : ℂ) * z ^ (m - 1) - 1‖ ≤ 4 * (m : ℝ) + 1 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_natCast, norm_pow, norm_one, mul_comm (4 : ℝ)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ (norm_root_gt_one hz).le (Nat.sub_le m 1)).trans
      (root_pow_norm_lt_four hm hev hz).le) (Nat.cast_nonneg _)) _

/-- Recover the trinomial from any complete enumeration of its distinct roots. -/
theorem subsetPoly_trinomial_eq (hm : 2 ≤ m) (v : Fin m → ℂ)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) :
    subsetPoly v Finset.univ = X ^ m - X + C (2 : ℂ) := by
  have hf : (intTrinomial m).map (algebraMap ℤ ℂ) = X ^ m - X + C (2 : ℂ) := by
    rw [intTrinomial, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
      map_C, _root_.map_ofNat]
  rw [← hf]
  symm
  refine map_eq_prod_X_sub_C_of_roots (intTrinomial_monic hm) (intTrinomial_degree hm) _ hv ?_
  intro i
  rw [hf, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  exact hr i

/-- All derivative ratios used by the constant-row formula lie between 1/10 and 10. -/
theorem trinomial_derivative_ratio (hm : 2 ≤ m) (hev : Even m) (v : Fin m → ℂ)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v) (i j : Fin m) :
    let f := subsetPoly v Finset.univ
    (1 / 10 : ℝ) * ‖f.derivative.eval (v j)‖ ≤ ‖f.derivative.eval (v i)‖ ∧
      ‖f.derivative.eval (v i)‖ ≤ 10 * ‖f.derivative.eval (v j)‖ := by
  intro f
  have he (a : Fin m) : f.derivative.eval (v a) = (m : ℂ) * v a ^ (m - 1) - 1 := by
    rw [show f = _ from subsetPoly_trinomial_eq hm v hr hv, derivative_add, derivative_sub,
      derivative_X_pow, derivative_X, derivative_C, add_zero]
    simp
  rw [he i, he j]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · linarith only [hm', root_derivative_lower (hr i), root_derivative_upper hm hev (hr j)]
  · linarith only [hm', root_derivative_lower (hr j), root_derivative_upper hm hev (hr i)]

end RSF

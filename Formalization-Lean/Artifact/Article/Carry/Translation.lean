import Artifact.Article.Orders.PolynomialDiscriminant
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Int.ModEq

/-! # Integral translation to the common residue root of the trinomial -/

namespace RSF
open Polynomial
variable {m : ℕ}

/-- Bézout gives a translate at the unique common residue root, even modulo
the full unsigned discriminant, which need not be squarefree. -/
theorem exists_trinomial_shift (hm : 2 ≤ m) (he : Even m) :
    ∃ r : ℤ, ((m : ℤ) - 1) * r ≡ 2 * m [ZMOD trinomialDiscFactor m] := by
  obtain ⟨s, t, h⟩ := (trinomialDiscFactor_coprime hm he).of_mul_right_right
  refine ⟨t * (2 * m), Int.modEq_iff_dvd.mpr ⟨s * (2 * m), ?_⟩⟩
  linear_combination -(2 * (m : ℤ)) * h

/-- For any such translate, the constant and linear terms are multiples
of the signed discriminant. The argument works modulo composite integers. -/
theorem trinomial_translate_coeffs (hm : 2 ≤ m) (he : Even m) {r : ℤ}
    (hr : ((m : ℤ) - 1) * r ≡ 2 * m [ZMOD trinomialDiscFactor m]) :
    (intTrinomial m).discr ∣ ((intTrinomial m).comp (X + C r)).coeff 0 ∧
    (intTrinomial m).discr ∣ ((intTrinomial m).comp (X + C r)).coeff 1 := by
  have hc := trinomialDiscFactor_coprime hm he
  have hd : (intTrinomial m).discr ∣ trinomialDiscFactor m := by
    rw [← abs_intTrinomial_discr hm he]
    exact (dvd_abs _ _).mpr (dvd_refl _)
  have hpow (x : ℤ) : x ^ (m - 1) * x = x ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hder : trinomialDiscFactor m ∣ (m : ℤ) * r ^ (m - 1) - 1 := by
    apply (hc.of_mul_right_right.pow_right (n := m - 1)).dvd_of_dvd_mul_left
    have heq := ((hr.pow (m - 1)).mul_left m).sub_right (((m : ℤ) - 1) ^ (m - 1))
    rw [mul_pow, mul_pow, mul_left_comm (m : ℤ), ← mul_sub_one,
      mul_left_comm (m : ℤ), mul_comm (m : ℤ) ((m : ℤ) ^ (m - 1)), hpow] at heq
    exact heq.dvd_iff.mpr (dvd_refl _)
  have hval : trinomialDiscFactor m ∣ r ^ m - r + 2 := by
    apply hc.of_mul_right_left.of_mul_right_right.dvd_of_dvd_mul_left
    have h := dvd_add (dvd_mul_of_dvd_right hder r) hr.dvd
    convert h using 1
    rw [← hpow r]
    ring
  rw [← taylor_apply, taylor_coeff_zero, taylor_coeff_one, intTrinomial,
    derivative_add, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
    add_zero, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_sub, eval_mul,
    eval_C, eval_pow, eval_X, eval_one]
  exact ⟨hd.trans hval, hd.trans hder⟩

theorem exists_trinomial_translate (hm : 2 ≤ m) (he : Even m) :
    ∃ r u v : ℤ, ((m : ℤ) - 1) * r ≡ 2 * m [ZMOD trinomialDiscFactor m] ∧
      ((intTrinomial m).comp (X + C r)).coeff 0 = (intTrinomial m).discr * u ∧
      ((intTrinomial m).comp (X + C r)).coeff 1 = (intTrinomial m).discr * v := by
  obtain ⟨r, hr⟩ := exists_trinomial_shift hm he
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := trinomial_translate_coeffs hm he hr
  exact ⟨r, u, v, hr, hu, hv⟩

/-- Translating both factors gives the translated integer polynomial over
the order, with both low coefficients divisible by the full discriminant. -/
theorem trinomial_translate_factorization {R : Type*} [CommRing R]
    {g h : R[X]} (hgh : g * h = (intTrinomial m).map (algebraMap ℤ R))
    (hm : 2 ≤ m) (he : Even m) {r : ℤ}
    (hr : ((m : ℤ) - 1) * r ≡ 2 * m [ZMOD trinomialDiscFactor m])
    {c : ℕ} {d : ℤ} (hd : (intTrinomial m).discr = (c : ℤ) ^ 2 * d) :
    let F := ((intTrinomial m).comp (X + C r)).map (algebraMap ℤ R)
    let G := g.comp (X + C (r : R))
    let H := h.comp (X + C (r : R))
    G * H = F ∧ ∃ u v : ℤ, F.coeff 0 = (c : R) ^ 2 * d * u ∧
      F.coeff 1 = (c : R) ^ 2 * d * v := by
  dsimp only
  constructor
  · rw [← mul_comp, hgh, Polynomial.map_comp, Polynomial.map_add, map_X, map_C,
      algebraMap_int_eq, Int.coe_castRingHom]
  · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := trinomial_translate_coeffs hm he hr
    refine ⟨u, v, ?_, ?_⟩ <;> simp only [coeff_map, hu, hv, hd, map_mul, map_pow, map_natCast,
      algebraMap_int_eq, Int.coe_castRingHom]

end RSF

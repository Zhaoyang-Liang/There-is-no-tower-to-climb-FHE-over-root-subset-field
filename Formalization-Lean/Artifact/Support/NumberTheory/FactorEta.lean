import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Dividing elements of a two-generator ideal by a square factor -/

namespace RSFBase
open Polynomial NumberField

variable {R K : Type*} [CommRing R] [Field K]

/-- In a factorization, the product of the two summands of the linear
coefficient is divisible by the constant coefficient. -/
theorem factor_xi_sq {F G H : R[X]} (hF : G * H = F)
    {D u v : R} (h0 : F.coeff 0 = D * u) (h1 : F.coeff 1 = D * v) :
    let ξ := G.coeff 1 * H.coeff 0
    ξ ^ 2 = D * (v * ξ - u * G.coeff 1 * H.coeff 1) := by
  rw [← hF, mul_coeff_zero] at h0
  rw [← hF, mul_coeff_one] at h1
  dsimp only
  linear_combination (G.coeff 1 * H.coeff 0) * h1 - (G.coeff 1 * H.coeff 1) * h0

/-- If ξ² = D w, every element of the ideal (ξ, D u) has square in D R. -/
theorem sq_mem_of_mem_span_pair {ξ D u w x : R} (hξ : ξ ^ 2 = D * w)
    (hx : x ∈ Ideal.span {ξ, D * u}) : ∃ y : R, x ^ 2 = D * y := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
  refine ⟨a ^ 2 * w + 2 * a * b * ξ * u + b ^ 2 * D * u ^ 2, ?_⟩
  linear_combination a ^ 2 * hξ

variable (i : R →ₐ[ℤ] K) {c : ℕ} {d : ℤ}

/-- Cancel a square factor after mapping to the field. -/
theorem map_div_sq_eq [CharZero K] {x y : R} (hc : 0 < c) (h : x ^ 2 = (c : R) ^ 2 * d * y) :
    (i x / c) ^ 2 = d * i y := by
  have hne : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [div_pow, ← map_pow, h, map_mul, map_mul, map_pow, map_natCast, map_intCast]
  field_simp

variable [Module.Finite ℤ R]

/-- Integrality and square divisibility follow already from an identity
in the original order. No maximality assumption on the order is used. -/
theorem integral_of_sq_eq_map {z : K} {y : R} (h : z ^ 2 = d * i y) :
    IsIntegral ℤ z ∧ IsIntegral ℤ (z ^ 2 / (d : K)) ∧
    ∃ w : 𝓞 K, z ^ 2 = d * (w : K) := by
  have hy : IsIntegral ℤ (i y) := (Algebra.IsIntegral.isIntegral y).map i
  refine ⟨IsIntegral.of_pow (n := 2) (by decide) ?_, ?_, ⟨i y, hy⟩, h⟩
  · rw [h]
    exact (isIntegral_intCast d).mul hy
  · rw [h]
    by_cases hd : (d : K) = 0
    · rw [hd, div_zero]
      exact isIntegral_zero
    · rwa [mul_div_cancel_left₀ _ hd]

/-- The quadratic identity for η and integrality of every divided element
of (ξ,F₀). The final square is divisible by d in the ring of integers. -/
theorem factor_eta [CharZero K] {F G H : R[X]} (hF : G * H = F)
    {u v : ℤ} (hc : 0 < c)
    (h0 : F.coeff 0 = (c : R) ^ 2 * d * u) (h1 : F.coeff 1 = (c : R) ^ 2 * d * v) :
    let ξ := G.coeff 1 * H.coeff 0
    let η := i ξ / c
    η ^ 2 = d * i (v * ξ - u * G.coeff 1 * H.coeff 1) ∧
    IsIntegral ℤ η ∧
    ∀ x ∈ Ideal.span {ξ, F.coeff 0},
      (∃ a b : R, i x / c = i a + η * i b) ∧
      IsIntegral ℤ (i x / c) ∧ IsIntegral ℤ ((i x / c) ^ 2 / (d : K)) ∧
      ∃ w : 𝓞 K, (i x / c) ^ 2 = d * (w : K) := by
  intro ξ η
  have hξ : ξ ^ 2 = (c : R) ^ 2 * d * (v * ξ - u * G.coeff 1 * H.coeff 1) :=
    factor_xi_sq hF h0 h1
  have hη := map_div_sq_eq i hc hξ
  refine ⟨hη, (integral_of_sq_eq_map i hη).1, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    refine ⟨b * c * d * u, a, ?_⟩
    have hne : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    simp only [η, h0, map_add, map_mul, map_pow, map_natCast, map_intCast]
    field_simp
    ring
  · rw [h0] at hx
    obtain ⟨y, hy⟩ := sq_mem_of_mem_span_pair hξ hx
    exact integral_of_sq_eq_map i (map_div_sq_eq i hc hy)

end RSFBase

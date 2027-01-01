import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination

/-! # The three multiples of η used in the conductor calculation -/

namespace RSFBase
open Polynomial

variable {R K : Type*} [CommRing R] [Field K] [CharZero K] (i : R →ₐ[ℤ] K)
  {F G H : R[X]} {c : ℕ} {d u v : ℤ}

/-- All three products lie in the original ring, with explicit preimages. -/
theorem factor_eta_multiples (hF : G * H = F) (hc : 0 < c)
    (h0 : F.coeff 0 = (c : R) ^ 2 * d * u) (h1 : F.coeff 1 = (c : R) ^ 2 * d * v) :
    let ξ := G.coeff 1 * H.coeff 0
    let η := i ξ / c
    i (c : R) * η = i ξ ∧
    i (G.coeff 0) * η = i (c * d * u * G.coeff 1) ∧
    i (H.coeff 0) * η = i (c * d * (v * H.coeff 0 - u * H.coeff 1)) := by
  intro ξ η
  rw [← hF, mul_coeff_zero] at h0
  rw [← hF, mul_coeff_one] at h1
  have hc' : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have cancel (a b : R) (h : a * ξ = c * b) : i a * η = i b := by
    dsimp only [η]
    rw [← mul_div_assoc, ← map_mul, h, map_mul, map_natCast, mul_div_cancel_left₀ _ hc']
  refine ⟨cancel _ _ rfl, cancel _ _ ?_, cancel _ _ ?_⟩
  · dsimp only [ξ]
    linear_combination G.coeff 1 * h0
  · dsimp only [ξ]
    linear_combination H.coeff 0 * h1 - H.coeff 1 * h0

/-- The ideal (c,G₀,H₀) multiplies η back into the original ring. -/
theorem factor_eta_mul_mem_range (hF : G * H = F) (hc : 0 < c)
    (h0 : F.coeff 0 = (c : R) ^ 2 * d * u) (h1 : F.coeff 1 = (c : R) ^ 2 * d * v)
    {x : R} (hx : x ∈ Ideal.span {(c : R), G.coeff 0, H.coeff 0}) :
    i x * (i (G.coeff 1 * H.coeff 0) / c) ∈ i.range := by
  obtain ⟨hC, hG, hH⟩ := factor_eta_multiples i hF hc h0 h1
  obtain ⟨a, y, hy, rfl⟩ := Ideal.mem_span_insert.mp hx
  obtain ⟨b, e, rfl⟩ := Ideal.mem_span_pair.mp hy
  rw [map_add, map_mul, map_add, map_mul, map_mul, add_mul, add_mul, mul_assoc,
      mul_assoc (i b), mul_assoc (i e), hC, hG, hH]
  exact add_mem (mul_mem (i.mem_range_self _) (i.mem_range_self _))
    (add_mem (mul_mem (i.mem_range_self _) (i.mem_range_self _))
      (mul_mem (i.mem_range_self _) (i.mem_range_self _)))

end RSFBase

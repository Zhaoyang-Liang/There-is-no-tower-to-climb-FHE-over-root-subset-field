import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Best polynomial approximation of a real-linear map on a complex disk -/

namespace RSFBase
open Polynomial
open scoped ComplexConjugate

variable {R : ℝ}

/-- A finite Fourier coefficient vanishes above the constant term and below
the first alias. This works without assuming that the exponent is coprime to n. -/
private theorem root_power_sum {n d : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hd : d ≠ 0) (hdn : d < n) :
    ∑ i ∈ Finset.range n, (ζ ^ d) ^ i = 0 := by
  have h : (ζ ^ d) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  exact (mul_eq_zero.mp ((geom_sum_mul (ζ ^ d) n).trans (sub_eq_zero.mpr h))).resolve_right
    (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hd hdn))

/-- Sampling more than deg(P)+1 points annihilates all the monomials
of the polynomial after multiplication by the angular coordinate. -/
theorem complexPolynomial_weighted_sum {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (r : ℂ) (P : ℂ[X]) (hn : P.natDegree + 1 < n) :
    ∑ i ∈ Finset.range n, ζ ^ i * P.eval (r * ζ ^ i) = 0 := by
  simp only [eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdn : d + 1 < n := Nat.lt_of_le_of_lt (Finset.mem_range.mp hd) hn
  calc
    _ = ∑ i ∈ Finset.range n, (P.coeff d * r ^ d) * (ζ ^ (d + 1)) ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← pow_mul ζ (d + 1), Nat.mul_comm, pow_mul, pow_succ]
      ring
    _ = 0 := by rw [← Finset.mul_sum, root_power_sum hζ (Nat.succ_ne_zero d) hdn, mul_zero]

/-- Some point already on the boundary incurs the full antiholomorphic error. -/
theorem complexPolynomial_error_boundary (a b : ℂ) (hR : 0 ≤ R) (P : ℂ[X]) :
    ∃ z : ℂ, ‖z‖ = R ∧ R * ‖b‖ ≤ ‖P.eval z - (a * z + b * conj z)‖ := by
  let Q := P - C a * X
  let n := Q.natDegree + 2
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hu (i : ℕ) : ‖ζ ^ i‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hn, one_pow]
  let z (i : ℕ) := (R : ℂ) * ζ ^ i
  let err (i : ℕ) := P.eval (z i) - (a * z i + b * conj (z i))
  have hw (i : ℕ) : ζ ^ i * err i = ζ ^ i * Q.eval ((R : ℂ) * ζ ^ i) - (R : ℂ) * b := by
    have hconj : ζ ^ i * conj (ζ ^ i) = 1 := by
      rw [Complex.mul_conj', hu, Complex.ofReal_one, one_pow]
    simp only [err, z, Q, eval_sub, eval_mul, eval_C, eval_X, map_mul, Complex.conj_ofReal]
    rw [← sub_sub, mul_sub]
    congr 1
    calc
      _ = (R : ℂ) * b * (ζ ^ i * conj (ζ ^ i)) := by ac_rfl
      _ = _ := by rw [hconj, mul_one]
  have hsum : ∑ i ∈ Finset.range n, ζ ^ i * err i = -(n • ((R : ℂ) * b)) := by
    simp only [hw, Finset.sum_sub_distrib]
    rw [complexPolynomial_weighted_sum hζ _ Q (Nat.lt_succ_self _), Finset.sum_const,
      Finset.card_range, zero_sub]
  have hle : ∑ _i ∈ Finset.range n, R * ‖b‖ ≤ ∑ i ∈ Finset.range n, ‖err i‖ := by
    have h := norm_sum_le (Finset.range n) (fun i => ζ ^ i * err i)
    rw [hsum] at h
    simpa only [norm_neg, nsmul_eq_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hR, hu, one_mul, Finset.sum_const, Finset.card_range] using h
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hn) hle
  exact ⟨z i, by dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, hu, mul_one], hi⟩

theorem complexPolynomial_error_lower (a b : ℂ) (hR : 0 ≤ R) (P : ℂ[X]) :
    ∃ z : ℂ, ‖z‖ ≤ R ∧ R * ‖b‖ ≤ ‖P.eval z - (a * z + b * conj z)‖ := by
  obtain ⟨z, hz, he⟩ := complexPolynomial_error_boundary a b hR P
  exact ⟨z, hz.le, he⟩

theorem complexPolynomial_error_exact (a b z : ℂ) :
    ‖(C a * X).eval z - (a * z + b * conj z)‖ = ‖z‖ * ‖b‖ := by
  rw [eval_mul, eval_C, eval_X, ← sub_sub, sub_self, zero_sub, norm_neg, norm_mul,
    Complex.norm_conj, mul_comm]

theorem complexPolynomial_error_upper (a b z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖(C a * X).eval z - (a * z + b * conj z)‖ ≤ R * ‖b‖ := by
  rw [complexPolynomial_error_exact]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg b)

/-- The sharp uniform error bound is attained by the linear polynomial aX. -/
theorem complexPolynomial_error_isLeast (a b : ℂ) (hR : 0 ≤ R) :
    IsLeast {r : ℝ | ∃ P : ℂ[X], ∀ z : ℂ, ‖z‖ ≤ R →
      ‖P.eval z - (a * z + b * conj z)‖ ≤ r} (R * ‖b‖) := by
  refine ⟨⟨C a * X, complexPolynomial_error_upper a b⟩, ?_⟩
  rintro r ⟨P, hP⟩
  obtain ⟨z, hz, he⟩ := complexPolynomial_error_lower a b hR P
  exact he.trans (hP z hz)

end RSFBase

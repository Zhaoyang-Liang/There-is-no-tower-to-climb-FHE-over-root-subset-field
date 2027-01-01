import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Trace.Basic

/-! # Traces of square roots of multiples of squarefree integers -/

namespace RSFBase

variable {K : Type*} [Field K] [NumberField K] {d : ℤ}

/-- Each mixed product of two conjugates divided by d is integral, since
its square is the product of two conjugates of z²/d. Summing gives Tr(z)²/d. -/
theorem trace_sq_div_isIntegral (z : K) (hz : IsIntegral ℤ (z ^ 2 / (d : K))) :
    IsIntegral ℤ (Algebra.trace ℚ K z ^ 2 / (d : ℚ)) := by
  rw [← isIntegral_algebraMap_iff (B := AlgebraicClosure ℚ), map_div₀,
    map_pow, map_intCast, trace_eq_sum_embeddings]
  simp only [sq, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine IsIntegral.sum _ fun σ _ => IsIntegral.sum _ fun τ _ => ?_
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [← div_eq_mul_inv, div_pow, mul_pow, sq (d : AlgebraicClosure ℚ), ← div_mul_div_comm]
  have hi (φ : K →ₐ[ℚ] AlgebraicClosure ℚ) :
      IsIntegral ℤ (φ z ^ 2 / (d : AlgebraicClosure ℚ)) := by
    simpa only [map_div₀, map_pow, map_intCast] using hz.map φ
  exact (hi τ).mul (hi σ)

/-- If the square of z is an integral multiple of the signed squarefree
integer d, then its rational trace is an integer multiple of d. -/
theorem trace_dvd_of_square_dvd (hd : Squarefree d) (z : K)
    (hz : IsIntegral ℤ (z ^ 2 / (d : K))) :
    ∃ t : ℤ, Algebra.trace ℚ K z = (d : ℚ) * (t : ℚ) := by
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne_zero
  have hsq := trace_sq_div_isIntegral z hz
  have ht : IsIntegral ℤ (Algebra.trace ℚ K z) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    simpa only [div_mul_cancel₀ _ hdQ] using hsq.mul (isIntegral_intCast d)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hsq
  change (a : ℚ) = _ at ha
  change (b : ℚ) = _ at hb
  have hda : d ∣ a := by
    apply (hd.dvd_pow_iff_dvd (n := 2) (by decide)).mp
    refine ⟨b, ?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_pow, Int.cast_mul, ha, hb, mul_div_cancel₀ _ hdQ]
  obtain ⟨t, rfl⟩ := hda
  exact ⟨t, ha.symm.trans (Int.cast_mul d t)⟩

/-- Trace pairing with e/d takes integral values on algebraic integers x
when e²/d is integral and d is squarefree. -/
theorem trace_mul_div_integral (hd : Squarefree d) (x e : K) (hx : IsIntegral ℤ x)
    (he : IsIntegral ℤ (e ^ 2 / (d : K))) :
    ∃ t : ℤ, algebraMap ℤ ℚ t = Algebra.trace ℚ K (x * e / (d : K)) := by
  have hxe : IsIntegral ℤ ((x * e) ^ 2 / (d : K)) := by
    rw [mul_pow, mul_div_assoc]
    exact (hx.pow 2).mul he
  obtain ⟨t, ht⟩ := trace_dvd_of_square_dvd hd (x * e) hxe
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne_zero
  have heq : x * e / (d : K) = (d : ℚ)⁻¹ • (x * e) := by
    rw [Algebra.smul_def, map_inv₀, map_intCast, div_eq_mul_inv, mul_comm]
  refine ⟨t, ?_⟩
  rw [heq, map_smul, smul_eq_mul, ht, inv_mul_cancel_left₀ hdQ]
  rfl

open scoped NumberField

/-- Ring-of-integers divisibility gives the quotient-integrality hypothesis. -/
theorem integral_sq_div_of_dvd (hd : d ≠ 0) (z : 𝓞 K) (hz : (d : 𝓞 K) ∣ z ^ 2) :
    IsIntegral ℤ ((z : K) ^ 2 / (d : K)) := by
  obtain ⟨y, hy⟩ := hz
  have h : (z : K) ^ 2 = (d : K) * (y : K) := by
    simpa only [map_pow, map_mul, map_intCast] using congrArg (algebraMap (𝓞 K) K) hy
  rw [h, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hd)]
  exact y.isIntegral_coe

/-- For a signed squarefree integer d, d | z² in the ring of integers
implies d | Tr(z) in ℤ. -/
theorem dvd_trace_of_dvd_square (hd : Squarefree d) (z : 𝓞 K)
    (hz : (d : 𝓞 K) ∣ z ^ 2) : d ∣ Algebra.trace ℤ (𝓞 K) z := by
  obtain ⟨t, ht⟩ := trace_dvd_of_square_dvd hd (z : K)
    (integral_sq_div_of_dvd hd.ne_zero z hz)
  refine ⟨t, Int.cast_injective (α := ℚ) ?_⟩
  rw [Algebra.coe_trace_int, ht, Int.cast_mul]

/-- The scaled trace pairing of the ring of integers against e/d is integral. -/
theorem trace_pairing_integral_of_dvd_square (hd : Squarefree d) (x e : 𝓞 K)
    (he : (d : 𝓞 K) ∣ e ^ 2) :
    ∃ t : ℤ, algebraMap ℤ ℚ t = Algebra.trace ℚ K ((x : K) * ((e : K) / (d : K))) := by
  rw [← mul_div_assoc]
  exact trace_mul_div_integral hd (x : K) (e : K) x.isIntegral_coe
    (integral_sq_div_of_dvd hd.ne_zero e he)

end RSFBase

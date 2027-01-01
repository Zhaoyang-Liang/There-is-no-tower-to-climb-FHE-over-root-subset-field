import Artifact.Support.LinearAlgebra.ExponentialScaling
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Ring.GeomSum

/-!
# Normalized Fourier matrices and perturbations of the nodes

The Vandermonde matrix on all m-th roots of any unit complex number is a
Fourier matrix up to phase factors and a permutation of rows. Its row
orthogonality follows directly from the geometric sum.
-/

namespace RSFBase
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {m : ℕ} {ω : Fin m → ℂ} {η : ℂ}

/-- The normalized matrix on a full set of roots of a unit complex number
is unitary, independently of the ordering of the roots. -/
theorem normalized_vandermonde_mem_unitary (hm : 0 < m)
    (hη : ‖η‖ = 1) (hω : ∀ i, ω i ^ m = η) (hinj : Function.Injective ω) :
    (Real.sqrt m : ℂ)⁻¹ • vandermonde ω ∈ unitaryGroup (Fin m) ℂ := by
  have hnorm (i : Fin m) : ‖ω i‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp
    rw [← norm_pow, hω, hη]
  have hself (i : Fin m) : ω i * conj (ω i) = 1 := by
    rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  have hgram : vandermonde ω * (vandermonde ω)ᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vandermonde_apply,
      Complex.star_def, map_pow, ← mul_pow, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => (ω i * conj (ω j)) ^ k)]
    by_cases h : i = j
    · subst j
      simp [hself]
    have hne : ω i * conj (ω j) ≠ 1 := by
      intro h1
      have hj : conj (ω j) ≠ 0 := right_ne_zero_of_mul (by rw [hself j]; exact one_ne_zero)
      exact h (hinj (mul_right_cancel₀ hj (h1.trans (hself j).symm)))
    have hpow : (ω i * conj (ω j)) ^ m = 1 := by
      rw [mul_pow, ← map_pow, hω, hω, Complex.mul_conj', hη, Complex.ofReal_one, one_pow]
    simp only [geom_sum_eq hne, hpow, sub_self, zero_div, h, ite_false, mul_zero]
  have hs : (Real.sqrt m : ℂ) ^ 2 = m := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Complex.star_def, map_inv₀, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    hgram, smul_smul, ← sq, inv_pow, hs, smul_smul, inv_mul_cancel₀ hm0, one_smul]

/-- The normalized Fourier operator has norm one. -/
theorem normalized_vandermonde_l2_opNorm_eq_one (hm : 0 < m) (hη : ‖η‖ = 1)
    (hω : ∀ i, ω i ^ m = η) (hinj : Function.Injective ω) :
    ‖(Real.sqrt m : ℂ)⁻¹ • vandermonde ω‖ = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact CStarRing.norm_of_mem_unitary (normalized_vandermonde_mem_unitary hm hη hω hinj)

/-- Exponentially perturbing the nodes on the scale 1/m gives a uniform
bound on the normalized Vandermonde transform. -/
theorem normalized_vandermonde_l2_opNorm_le_of_exp (hm : 0 < m) (hη : ‖η‖ = 1)
    (hω : ∀ i, ω i ^ m = η) (hinj : Function.Injective ω)
    (v z : Fin m → ℂ) (hv : ∀ i, v i = ω i * Complex.exp (z i / m))
    {C : ℝ} (hC : 0 ≤ C) (hz : ∀ i, ‖z i‖ ≤ C) :
    ‖(Real.sqrt m : ℂ)⁻¹ • vandermonde v‖ ≤ Real.exp C := by
  let F := (Real.sqrt m : ℂ)⁻¹ • vandermonde ω
  let x := fun j : Fin m => (j.val : ℂ) / m
  have hx (j : Fin m) : ‖x j‖ ≤ 1 := by
    rw [show x j = _ from rfl, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast j.isLt.le)
  have he : (Real.sqrt m : ℂ)⁻¹ • vandermonde v =
      Matrix.of (fun i j => F i j * Complex.exp (z i * x j)) := by
    ext i j
    simp only [F, x, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, vandermonde_apply, hv,
      mul_pow, ← Complex.exp_nat_mul, mul_div_assoc', mul_comm (j.val : ℂ), mul_assoc,
      div_mul_eq_mul_div]
  have hb := l2_opNorm_exp_mul_le F z x hC hz hx
  rw [he]
  unfold F at hb
  rwa [normalized_vandermonde_l2_opNorm_eq_one hm hη hω hinj, one_mul] at hb

end RSFBase

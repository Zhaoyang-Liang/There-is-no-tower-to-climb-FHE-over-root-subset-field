import Artifact.Article.Bootstrap.LocalRecovery

/-! # Directional sensitivity and cancellation of forward and inverse transforms -/

noncomputable section
namespace RSF
open RSFBase Matrix Real

theorem sensitivity_slopes (x J ε : ℝ) :
    HasDerivAt (fun t => idealPerturbed x ε ((J+2)*t) 0)
      ((J+2) * cos (2*π*x)) 0 ∧
    HasDerivAt (fun t => idealPerturbed x ε 0 ((J+2)*t))
      (-(ε*(J+2)) * sin (2*π*x)) 0 := by
  constructor
  · rw [show (fun t => idealPerturbed x ε ((J+2)*t) 0) = dampedSine x (J+2) 0 by
          funext t; simp [idealPerturbed, dampedSine, mul_comm]]
    simpa using damped_initial x (J+2) 0
  · rw [show (fun t => idealPerturbed x ε 0 ((J+2)*t)) = dampedSine x 0 (ε*(J+2)) by
          funext t; simp [idealPerturbed, dampedSine, mul_assoc]]
    simpa using damped_initial x 0 (ε*(J+2))

theorem sensitivity_ratio {x γ J ε : ℝ} (hx : |x| ≤ γ) (hγ : γ ≤ 1/8)
    (hJ : 0 ≤ J) (he : ε = 1 ∨ ε = -1) :
    |deriv (fun t => idealPerturbed x ε 0 ((J+2)*t)) 0| /
        |deriv (fun t => idealPerturbed x ε ((J+2)*t) 0) 0| = |tan (2*π*x)| ∧
      |tan (2*π*x)| ≤ 2*π*γ / (1 - 2*π^2*γ^2) := by
  have hg := (abs_nonneg x).trans hx
  have harg : |2*π*x| ≤ 2*π*γ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have htop : 2*π*γ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right pi_le_four hg
    linarith
  have hlow : 0 < 1 - 2*π^2*γ^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) htop 2]
  have hc : 1 - 2*π^2*γ^2 ≤ cos (2*π*x) := by
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    have hsq := pow_le_pow_left₀ (abs_nonneg _) harg 2
    rw [sq_abs] at hsq
    linarith
  have hc' := hlow.trans_le hc
  obtain ⟨hr,hi⟩ := sensitivity_slopes x J ε
  rw [hr.deriv, hi.deriv, tan_eq_sin_div_cos, abs_div, abs_mul, abs_neg, abs_mul, abs_mul]
  constructor
  · have he' : |ε| = 1 := by rcases he with rfl | rfl <;> simp
    rw [he', one_mul, mul_div_mul_left _ _ (by positivity : |J+2| ≠ 0)]
  · rw [abs_of_pos hc']
    exact div_le_div₀ (by positivity) (abs_sin_le_abs.trans harg) hlow hc

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem cancellation_matrix (S : Matrix I I ℂ) (hs : IsUnit S.det)
    (a b : I → ℂ) (x : I → ℝ) :
    diagonal b * S * diagonal (fun i => (cos (2*π*x i) : ℂ)) * S⁻¹ * diagonal a =
    diagonal b * diagonal a - (2:ℂ) •
      (diagonal b * S * diagonal (fun i => (sin (π*x i) : ℂ)^2) * S⁻¹ * diagonal a) := by
  let M := diagonal (fun i => (sin (π*x i) : ℂ)^2)
  have he : diagonal (fun i => (cos (2*π*x i) : ℂ)) = 1 - (2:ℂ) • M := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [M, diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        smul_eq_mul]
      rw [mul_assoc, Real.cos_two_mul_eq_one_sub, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    · simp [M, hij]
  rw [he, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc (diagonal b) S S⁻¹,
    Matrix.mul_nonsing_inv S hs, Matrix.mul_one]

theorem active_identity (a b u : I → ℂ) (k : I) (h : a k * b k = 1) :
    ((diagonal b * diagonal a) *ᵥ u) k = u k := by
  rw [← mulVec_mulVec, mulVec_diagonal, mulVec_diagonal, ← mul_assoc, mul_comm (b k), h, one_mul]

end RSF

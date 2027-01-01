import Artifact.Support.LinearAlgebra.RowOperator
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A complex row acting on real Euclidean inputs -/

noncomputable section
namespace RSFBase
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- The real-linear functional given by a complex row. -/
def realRowOperator (s : ι → ℂ) : EuclideanSpace ℝ ι →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x : EuclideanSpace ℝ ι => ∑ i, s i * (x i : ℂ)
    map_add' := by
      intro x y
      simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      simp [Complex.real_smul, Finset.mul_sum, mul_left_comm]
  }

theorem realRowOperator_apply (s : ι → ℂ) (x : EuclideanSpace ℝ ι) :
    realRowOperator s x = ∑ i, s i * (x i : ℂ) := rfl

private theorem exists_align_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  refine ⟨conj z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hn, Complex.ofReal_re]

/-- The squared norm of a real projection of the rotated row. -/
theorem sum_sq_re_mul (s : ι → ℂ) (u : ℂ) (hu : ‖u‖ = 1) :
    (∑ i, (u * s i).re ^ 2) =
      ((∑ i, ‖s i‖ ^ 2) + (u ^ 2 * ∑ i, s i ^ 2).re) / 2 := by
  rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ‖s i‖ = ‖u * s i‖ := by rw [norm_mul, hu, one_mul]
  rw [he, ← mul_pow]
  generalize u * s i = z
  rw [Complex.sq_norm, Complex.normSq_apply, sq z, Complex.mul_re]
  ring

private theorem realRowOperator_projection (s : ι → ℂ) (x : EuclideanSpace ℝ ι) (u : ℂ) :
    (u * realRowOperator s x).re = ∑ i, (u * s i).re * x i := by
  rw [realRowOperator_apply, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; simp [Complex.mul_re]

private theorem norm_realRowOperator_sq_le (s : ι → ℂ) :
    ‖realRowOperator s‖ ^ 2 ≤ ((∑ i, ‖s i‖ ^ 2) + ‖∑ i, s i ^ 2‖) / 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine (realRowOperator s).opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  obtain ⟨u, hu, he⟩ := exists_align_phase (realRowOperator s x)
  rw [← he, realRowOperator_projection]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [sum_sq_re_mul s u hu]
  have hr := Complex.re_le_norm (u ^ 2 * ∑ i, s i ^ 2)
  rw [norm_mul, norm_pow, hu, one_pow, one_mul] at hr
  exact div_le_div_of_nonneg_right (add_le_add_right hr _) (by norm_num)

private theorem sum_sq_re_mul_le (s : ι → ℂ) (u : ℂ) (hu : ‖u‖ = 1) :
    (∑ i, (u * s i).re ^ 2) ≤ ‖realRowOperator s‖ ^ 2 := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (u * s i).re)
  have hx : ‖x‖ ^ 2 = ∑ i, (u * s i).re ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Real.norm_eq_abs]
  have h : ‖x‖ ^ 2 ≤ ‖realRowOperator s‖ * ‖x‖ := by
    calc
      _ = (u * realRowOperator s x).re := by rw [hx, realRowOperator_projection]; simp [x, sq]
      _ ≤ ‖u * realRowOperator s x‖ := Complex.re_le_norm _
      _ ≤ _ := by rw [norm_mul, hu, one_mul]; exact (realRowOperator s).le_opNorm x
  rw [← hx]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rcases (norm_nonneg x).eq_or_lt with hz | hp
  · rw [← hz]; exact norm_nonneg _
  rw [sq] at h
  exact le_of_mul_le_mul_right h hp

/-- Exact real-input operator norm, by rotating the row and maximizing the
real projection. The formula also covers zero rows and empty index types. -/
theorem norm_realRowOperator_sq (s : ι → ℂ) :
    ‖realRowOperator s‖ ^ 2 = ((∑ i, ‖s i‖ ^ 2) + ‖∑ i, s i ^ 2‖) / 2 := by
  apply le_antisymm (norm_realRowOperator_sq_le s)
  obtain ⟨u, hu, he⟩ := exists_align_phase (∑ i, s i ^ 2)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  have hv' : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow, hv, hu, one_pow]
  rw [← he, ← hv, ← sum_sq_re_mul s v hv']
  exact sum_sq_re_mul_le s v hv'

end RSFBase

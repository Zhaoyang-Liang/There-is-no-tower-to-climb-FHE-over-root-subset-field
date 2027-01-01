import Artifact.Support.HomomorphicEncryption.DoubleResidual
import Artifact.Support.Analysis.DoubleRounding

/-! # Evaluation of rounding errors in an arbitrary integral basis -/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module
open scoped nonZeroDivisors

variable {R K ι : Type*} [CommRing R] [Fintype ι] (b : Basis ι ℤ R)

/-- Sum of absolute values in a row of the evaluation matrix. -/
def slotRowL1 (σ : R →+* ℂ) : ℝ := ∑ i, ‖σ (b i)‖

/-- Worst-case contribution of two coefficientwise rounding residuals. -/
def slotRoundBound (σ : R →+* ℂ) (s : R) : ℝ :=
  slotRowL1 b σ * (1 + ‖σ s‖) / 2

theorem slotRowL1_nonneg (σ : R →+* ℂ) : 0 ≤ slotRowL1 b σ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_eval_le_slotRowL1 (σ : R →+* ℂ) (x : R) {B : ℝ}
    (hx : ∀ i, |(b.repr x i : ℝ)| ≤ B) : ‖σ x‖ ≤ B * slotRowL1 b σ := by
  conv_lhs => rw [← b.sum_repr x, map_sum]
  rw [slotRowL1, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)

/-- Every single balanced digit is bounded independently of the selected level. -/
theorem norm_eval_basisDigit {G : ℕ} (hG : Odd G) (σ : R →+* ℂ) (x : R) (j : ℕ) :
    ‖σ (basisDigit b G x j)‖ ≤ ((G : ℝ) - 1) * slotRowL1 b σ / 2 := by
  rw [← div_mul_eq_mul_div]
  apply norm_eval_le_slotRowL1
  intro i
  have hc : 2 * |b.repr (basisDigit b G x j) i| < (G : ℤ) := basisDigit_bound b hG x j i
  have hi : 2 * |b.repr (basisDigit b G x j) i| ≤ (G : ℤ) - 1 := by omega
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact_mod_cast hi

variable [IsDomain R] [CharZero R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]

/-- The same row evaluates the localized basis over the rationals. -/
theorem eval_eq_sum_basisCoordinate (f : K →+* ℂ) (x : K) :
    f x = ∑ i, (basisCoordinate b x i : ℂ) * f (algebraMap R K (b i)) := by
  let _ : Module.Finite ℤ R := Module.Finite.of_basis b
  let D := b.localizationLocalization ℚ ℤ⁰ K
  conv_lhs => rw [← D.sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul]
  have hf (r : ℚ) : f (algebraMap ℚ K r) = (r : ℂ) := map_ratCast f r
  simp only [D, Basis.localizationLocalization_apply, basisCoordinate, hf, Complex.ofReal_ratCast]

theorem norm_eval_le_of_basisCoordinate (f : K →+* ℂ) (x : K) {B : ℝ}
    (hx : ∀ i, |basisCoordinate b x i| ≤ B) :
    ‖f x‖ ≤ B * slotRowL1 b (f.comp (algebraMap R K)) := by
  rw [eval_eq_sum_basisCoordinate b, slotRowL1, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)

theorem norm_eval_roundError (f : K →+* ℂ) (x : K) :
    ‖f (roundError (algebraMap R K) (basisRound b) x)‖ ≤
      slotRowL1 b (f.comp (algebraMap R K)) / 2 := by
  rw [← one_mul (slotRowL1 b _), ← div_mul_eq_mul_div]
  exact norm_eval_le_of_basisCoordinate b f _ (abs_basisCoordinate_roundError b x)

/-- Combine any common coordinate rounding bound on both components of a pair. -/
theorem norm_eval_pairError_of_bound (f : K →+* ℂ) (s : R) (x : K × K) {B : ℝ}
    (h₀ : ∀ i, |basisCoordinate b (roundError (algebraMap R K) (basisRound b) x.1) i| ≤ B)
    (h₁ : ∀ i, |basisCoordinate b (roundError (algebraMap R K) (basisRound b) x.2) i| ≤ B) :
    ‖f (pairError (algebraMap R K) (basisRound b) s x)‖ ≤
      2 * B * slotRoundBound b (f.comp (algebraMap R K)) s := by
  let σ := f.comp (algebraMap R K)
  rw [pairError, map_add, map_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (norm_eval_le_of_basisCoordinate b f _ h₀)
    (mul_le_mul_of_nonneg_right (norm_eval_le_of_basisCoordinate b f _ h₁)
      (norm_nonneg _))).trans ?_
  change B * slotRowL1 b σ + B * slotRowL1 b σ * ‖σ s‖ ≤ 2 * B * slotRoundBound b σ s
  rw [slotRoundBound]
  exact le_of_eq (by ring)

theorem norm_eval_pairError (f : K →+* ℂ) (s : R) (x : K × K) :
    ‖f (pairError (algebraMap R K) (basisRound b) s x)‖ ≤
      slotRoundBound b (f.comp (algebraMap R K)) s := by
  simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using
    norm_eval_pairError_of_bound b f s x (abs_basisCoordinate_roundError b x.1)
      (abs_basisCoordinate_roundError b x.2)

/-- The odd denominator excludes both endpoint ties. The improvement over
a half-unit bound is retained even when p = 1. -/
theorem abs_basisCoordinate_roundError_div {p : ℕ} (hp : Odd p) (z : R) (i : ι) :
    |basisCoordinate b (roundError (algebraMap R K) (basisRound b)
      (algebraMap R K z / p)) i| ≤ ((p : ℝ) - 1) / (2 * p) := by
  have he : basisCoordinate b (algebraMap R K z / p) i = (b.repr z i : ℝ) / p := by
    simpa only [Nat.cast_one, one_mul, basisCoordinate_algebraMap] using
      basisCoordinate_scale b 1 p (algebraMap R K z) i
  rw [basisCoordinate_roundError, he, abs_sub_comm]
  have h := halfIntegerDist_div_odd hp (b.repr z i)
  have hp' := hp.pos
  calc
    _ ≤ 1 / 2 - 1 / (2 * (p : ℝ)) := by
      linarith [abs_sub_roundTiesToEven_add_halfIntegerDist ((b.repr z i : ℝ) / p)]
    _ = _ := by field_simp

/-- The sharper phase bound for the actual pair divided by an odd integer. -/
theorem norm_eval_pairError_div {p : ℕ} (hp : Odd p) (f : K →+* ℂ) (s : R) (x : R × R) :
    ‖f (pairError (algebraMap R K) (basisRound b) s (pairDiv (algebraMap R K) p x))‖ ≤
      (((p : ℝ) - 1) / p) * slotRoundBound b (f.comp (algebraMap R K)) s := by
  have h := norm_eval_pairError_of_bound b f s (pairDiv (algebraMap R K) p x)
    (abs_basisCoordinate_roundError_div b hp x.1) (abs_basisCoordinate_roundError_div b hp x.2)
  rwa [show 2 * (((p : ℝ) - 1) / (2 * p)) = ((p : ℝ) - 1) / p by
    rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]] at h

end RSFBase.HomomorphicEncryption

import Artifact.Support.Analysis.PeriodicSine
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Periodic recovery of normalized coefficients under a complex evaluation matrix -/

noncomputable section
namespace RSFBase
open Matrix
open scoped Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Undo evaluation, then divide by the normalization factor. -/
def idealCoeffToSlot (S : Matrix ι ι ℂ) (J : ℝ) (y : ι → ℂ) : ι → ℂ :=
  fun i => (S⁻¹ *ᵥ y) i / ((J + 2 : ℝ) : ℂ)

/-- The sine transform on complex coordinates agrees with real sine on the real axis. -/
def idealEvalMod (J : ℝ) (z : ι → ℂ) : ι → ℂ :=
  fun i => Complex.sin (((2 * π * (J + 2) : ℝ) : ℂ) * z i)

/-- Evaluate the rescaled coefficients and set the unselected coordinates to zero. -/
def idealSlotToCoeff (S : Matrix ι ι ℂ) (D : Set ι) (z : ι → ℂ) : ι → ℂ :=
  D.indicator (S *ᵥ fun i => z i / ((2 * π : ℝ) : ℂ))

/-- Composition in the order in which the maps act, including the final decoding scale. -/
def idealRefresh (S : Matrix ι ι ℂ) (D : Set ι) (J t : ℝ) (y : ι → ℂ) : ι → ℂ :=
  (t : ℂ) • idealSlotToCoeff S D (idealEvalMod J (idealCoeffToSlot S J y))

/-- The intermediate coordinates are real when the source coefficients are real. -/
theorem idealCoeffToSlot_eval (S : Matrix ι ι ℂ) (hS : IsUnit S.det)
    (J : ℝ) (w : ι → ℝ) :
    idealCoeffToSlot S J (S *ᵥ fun i => (w i : ℂ)) =
      fun i => ((w i / (J + 2) : ℝ) : ℂ) := by
  funext i
  rw [idealCoeffToSlot, mulVec_mulVec, nonsing_inv_mul _ hS, one_mulVec, Complex.ofReal_div]

omit [Fintype ι] [DecidableEq ι] in
/-- The integer part disappears in every coordinate. -/
theorem idealEvalMod_lift {J : ℝ} (hJ : 0 ≤ J) (x : ι → ℝ) (h : ι → ℤ) :
    idealEvalMod J (fun i => (((x i + h i) / (J + 2) : ℝ) : ℂ)) =
      fun i => (Real.sin (2 * π * x i) : ℂ) := by
  funext i
  have hj : J + 2 ≠ 0 := by positivity
  rw [idealEvalMod, ← Complex.ofReal_mul, ← Complex.ofReal_sin, mul_assoc,
    mul_div_cancel₀ _ hj, sin_two_pi_add_int]

/-- Periodic recovery in the coefficient basis, before any choice of an integral lattice. -/
theorem idealRefresh_eval (S : Matrix ι ι ℂ) (hS : IsUnit S.det)
    (D : Set ι) {J : ℝ} (hJ : 0 ≤ J) (t : ℝ) (x : ι → ℝ) (h : ι → ℤ) :
    idealRefresh S D J t (S *ᵥ fun i => ((x i + h i : ℝ) : ℂ)) =
      (t : ℂ) • D.indicator (S *ᵥ fun i => (scaledSin (x i) : ℂ)) := by
  rw [idealRefresh, idealCoeffToSlot_eval S hS J (fun i => x i + h i),
    idealEvalMod_lift hJ x h, idealSlotToCoeff]
  simp only [scaledSin, Complex.ofReal_div]

/-- Normalized real coordinates after the integral change of basis. -/
def normalizedPhase (R : Matrix ι ι ℤ) (q : ℤ) (v : ι → ℤ) : ι → ℝ :=
  fun i => ((R *ᵥ v) i : ℝ) / q

/-- The complex values of an integral vector at an integer scale. -/
def normalizedEvaluation (M : Matrix ι ι ℂ) (q : ℤ) (v : ι → ℤ) : ι → ℂ :=
  fun i => (M *ᵥ fun j => (v j : ℂ)) i / q

variable (S M : Matrix ι ι ℂ) (R : Matrix ι ι ℤ)
  (hM : M = S * R.map (algebraMap ℤ ℂ)) {q : ℤ}

include hM
omit [DecidableEq ι] in
/-- The two evaluation formulas agree after dividing by the scale. -/
theorem normalizedEvaluation_eq (q : ℤ) (v : ι → ℤ) :
    normalizedEvaluation M q v = S *ᵥ fun i => (normalizedPhase R q v i : ℂ) := by
  have he : R.map (algebraMap ℤ ℂ) *ᵥ (fun i => (v i : ℂ)) =
      (fun i => ((R *ᵥ v) i : ℂ)) := by
    exact funext fun i => ((algebraMap ℤ ℂ).map_mulVec R v i).symm
  unfold normalizedEvaluation
  rw [hM, ← mulVec_mulVec, he]
  funext i
  simp only [normalizedPhase, Complex.ofReal_div, Complex.ofReal_intCast]
  simp only [mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

omit [DecidableEq ι] in
/-- A change by a modulus multiple produces the integer shift R u. -/
theorem normalizedEvaluation_lift (hq : q ≠ 0) (v u : ι → ℤ) :
    normalizedEvaluation M q (v + q • u) =
      S *ᵥ fun i => ((normalizedPhase R q v i + (R *ᵥ u) i : ℝ) : ℂ) := by
  rw [normalizedEvaluation_eq S M R hM]
  congr 1
  funext i
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  simp only [normalizedPhase, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_add, Int.cast_mul, add_div, mul_div_cancel_left₀ _ hqr]

omit [DecidableEq ι] in
/-- The recovered target equals the evaluation of the original coefficients at scale q/t. -/
theorem normalizedEvaluation_target (D : Set ι) (q : ℤ) (t : ℝ) (v : ι → ℤ) :
    (t : ℂ) • D.indicator (S *ᵥ fun i => (normalizedPhase R q v i : ℂ)) =
      D.indicator (fun i => (M *ᵥ fun j => (v j : ℂ)) i / ((q / t : ℝ) : ℂ)) := by
  rw [← normalizedEvaluation_eq S M R hM q v]
  funext i
  rw [Pi.smul_apply, smul_eq_mul, ← Set.indicator_const_mul]
  congr 2
  funext j
  rw [normalizedEvaluation, Complex.ofReal_div, Complex.ofReal_intCast, div_div_eq_mul_div,
    mul_comm _ (t : ℂ), mul_div_assoc]

/-- Exact decoded output for an arbitrary integral lift. -/
theorem idealRefresh_integral (hS : IsUnit S.det) (D : Set ι) (hq : q ≠ 0)
    {J : ℝ} (hJ : 0 ≤ J) (t : ℝ) (v u : ι → ℤ) :
    idealRefresh S D J t (normalizedEvaluation M q (v + q • u)) =
      (t : ℂ) • D.indicator (S *ᵥ fun i => (scaledSin (normalizedPhase R q v i) : ℂ)) := by
  rw [normalizedEvaluation_lift S M R hM hq]
  exact idealRefresh_eval S hS D hJ t _ (R *ᵥ u)

/-- Coordinatewise congruence suffices, without a preselected quotient vector. -/
theorem idealRefresh_of_dvd_sub (hS : IsUnit S.det) (D : Set ι) (hq : q ≠ 0)
    {J : ℝ} (hJ : 0 ≤ J) (t : ℝ) (v w : ι → ℤ) (hw : ∀ i, q ∣ w i - v i) :
    idealRefresh S D J t (normalizedEvaluation M q w) =
      (t : ℂ) • D.indicator (S *ᵥ fun i => (scaledSin (normalizedPhase R q v i) : ℂ)) := by
  choose u hu using hw
  have he : w = v + q • u := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hu]
    abel
  rw [he]
  exact idealRefresh_integral S M R hM hS D hq hJ t v u

end RSFBase

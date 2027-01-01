import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Real symmetric quadratic forms on the plane -/

noncomputable section
namespace RSFBase

structure PlaneForm where
  xx : ℝ
  xy : ℝ
  yy : ℝ

namespace PlaneForm
open Matrix
variable (H : PlaneForm)

def mat : Matrix (Fin 2) (Fin 2) ℝ := !![H.xx, H.xy; H.xy, H.yy]

def eval (x y : ℝ) := H.xx * x^2 + 2*H.xy*x*y + H.yy * y^2

def gap : ℂ := ⟨H.xx - H.yy, 2 * H.xy⟩

def largest := (H.xx + H.yy + ‖H.gap‖) / 2

theorem eval_eq (x y : ℝ) :
    H.eval x y = ![x,y] ⬝ᵥ H.mat *ᵥ ![x,y] := by
  simp [eval, mat, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem gap_sq : ‖H.gap‖ ^ 2 = (H.xx - H.yy)^2 + 4 * H.xy^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [gap]
  ring

theorem det_shift (t : ℝ) :
    (H.mat - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      ((2*t - (H.xx+H.yy))^2 - ‖H.gap‖^2)/4 := by
  rw [det_fin_two, gap_sq]
  simp [mat]
  ring

/-- The chosen closed form is the largest root of the real characteristic equation. -/
theorem largest_spec :
    IsGreatest {t : ℝ | (H.mat - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0} H.largest := by
  constructor
  · change (H.mat - H.largest • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0
    rw [det_shift, largest]
    ring
  · intro t ht
    simp only [Set.mem_ofPred_eq, det_shift] at ht
    have hs : (2*t - (H.xx+H.yy))^2 = ‖H.gap‖^2 := by linarith
    have h := (sq_le_sq.mp hs.le).trans_eq (abs_of_nonneg (norm_nonneg _))
    unfold largest
    linarith [le_trans (le_abs_self _) h]

theorem eval_le {x y : ℝ} (h : x^2 + y^2 = 1) : H.eval x y ≤ H.largest := by
  let z : ℂ := ⟨x,y⟩
  have hn : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
    simpa [z, sq] using h
  have hl := Complex.re_le_norm (H.gap * star (z^2))
  rw [norm_mul, norm_star, norm_pow, hn, one_pow, mul_one] at hl
  simp only [gap, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    sq z, Complex.mul_im, z] at hl
  unfold eval largest gap
  linarith only [hl, congrArg (fun t => (H.xx+H.yy)*t) h]

/-- I − 2λH, as used in the exponential moment of a quadratic loss. -/
def shifted (t : ℝ) : PlaneForm := ⟨1-2*t*H.xx, -2*t*H.xy, 1-2*t*H.yy⟩

theorem shifted_mat (t : ℝ) : (H.shifted t).mat = 1 - (2*t) • H.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, shifted]

def determinant := H.xx*H.yy - H.xy^2

theorem det_mat : H.mat.det = H.determinant := by rw [mat, det_fin_two_of, determinant, sq]

def inverseForm (x y : ℝ) :=
  (H.yy*x^2 - 2*H.xy*x*y + H.xx*y^2) / H.determinant

theorem inverseForm_eq (x y : ℝ) (hd : H.determinant ≠ 0) :
    H.inverseForm x y = ![x,y] ⬝ᵥ H.mat⁻¹ *ᵥ ![x,y] := by
  let v := ![(H.yy*x-H.xy*y)/H.determinant, (H.xx*y-H.xy*x)/H.determinant]
  have he : H.mat *ᵥ v = ![x,y] := by
    funext i
    fin_cases i <;> simp [mat, v, mulVec, dotProduct, Fin.sum_univ_succ] <;>
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd] <;>
      unfold determinant <;> ring
  have he' : H.mat⁻¹ *ᵥ ![x,y] = v := by
    rw [← he, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rwa [det_mat])),
      one_mulVec]
  rw [he']
  simp [v, dotProduct, Fin.sum_univ_succ, inverseForm]
  ring

end PlaneForm
end RSFBase

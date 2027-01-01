import Artifact.Article.Certificates.RowRanges
import Artifact.Article.Certificates.RowDet
import Artifact.Support.LinearAlgebra.GramThree
import Artifact.Support.LinearAlgebra.WeightedHadamard

/-! # A two-index check for the ordinary three-row determinants

The diagonal Gram values supply the squared weights. The two determinant
bounds share the product of all three weights squared. Thus no direct
three-index evaluation is needed for a triple passing the pair checks.
-/

noncomputable section
namespace RSF.RowCheck
open RSFBase RSFBase.GaussianBounds

def weight (d : GaussianInt) : ℝ := Real.sqrt (d.re : ℝ)

theorem diagonalOK.square {d : GaussianInt} (h : diagonalOK d) :
    weight d ^ 2 = (d.re : ℝ) ∧ 40 * (B : ℝ) ≤ weight d ^ 2 ∧
    (d : ℂ) = (weight d : ℂ) ^ 2 := by
  have hh : 40 * (B : ℝ) ≤ (d.re : ℝ) := by exact_mod_cast h.1
  have hd : weight d ^ 2 = (d.re : ℝ) :=
    Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ 40 * B).trans hh)
  refine ⟨hd, hd.symm ▸ hh, ?_⟩
  rw [← Complex.ofReal_pow, hd, GaussianInt.toComplex_def, h.2]
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.ofReal_intCast]

theorem small.bound {a b x : GaussianInt} (h : small a b x)
    (ha : diagonalOK a) (hb : diagonalOK b) :
    ‖(x : ℂ)‖ ≤ 331 / 1000 * (weight a * weight b) := by
  unfold small at h
  have hh : 1000 ^ 2 * (x.norm : ℝ) ≤ 331 ^ 2 * ((a.re : ℝ) * b.re) := by exact_mod_cast h
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq, ← ha.square.1, ← hb.square.1,
    ← mul_pow, ← mul_pow, ← mul_pow] at hh
  have hu := le_of_sq_le_sq hh (by unfold weight; positivity)
  linarith only [hu]

private theorem value_det3 (s : ℕ → ℕ → GaussianInt) (u : Fin 3 → ℕ) :
    (Matrix.of fun i j => (s (u i) (u j) : ℂ)).det =
      (det3 s (u 0) (u 1) (u 2) : ℂ) := by
  simpa only [scaled, one_pow, Nat.cast_one, div_one] using det3_scaled s u 1

theorem detOK_of_complex {s h : GaussianInt}
    (hl : 10000 * (B : ℝ)^3 ≤ (h : ℂ).re)
    (hu : ‖(s : ℂ)‖ ≤ 331 / 1000 * (h : ℂ).re) : detOK s h := by
  rw [← GaussianInt.intCast_re] at hl hu
  refine ⟨by exact_mod_cast hl, ?_⟩
  have hc : 1000 * ‖(s : ℂ)‖ ≤ 331 * (h.re : ℝ) := by linarith only [hu]
  have ht := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm] at ht
  exact_mod_cast ht

theorem ordinary_det (s h : ℕ → ℕ → GaussianInt) (u : Fin 3 → ℕ)
    (hd : ∀ i, diagonalOK (h (u i) (u i)))
    (hh : ∀ i j, i ≠ j → small (h (u i) (u i)) (h (u j) (u j)) (h (u i) (u j)))
    (hs : ∀ i j, small (h (u i) (u i)) (h (u j) (u j)) (s (u i) (u j))) :
    detOK (det3 s (u 0) (u 1) (u 2)) (det3 h (u 0) (u 1) (u 2)) := by
  let w := fun i => weight (h (u i) (u i))
  let V := w 0 ^ 2 * w 1 ^ 2 * w 2 ^ 2
  have hw (i) : 0 ≤ w i := Real.sqrt_nonneg _
  have hp : (0 : ℝ) ≤ 331 / 1000 := by norm_num
  have ha := hadamard_three (A := Matrix.of fun i j => (s (u i) (u j) : ℂ)) hp hw
    (fun i j => (hs i j).bound (hd i) (hd j))
  have hb := gram_three_lower (A := Matrix.of fun i j => (h (u i) (u j) : ℂ)) hp hw
    (fun i => (hd i).square.2.2) (fun i j hij => (hh i j hij).bound (hd i) (hd j))
  rw [value_det3] at ha hb
  have he (i) : 40 * (B : ℝ) ≤ w i ^ 2 := (hd i).square.2.1
  have hv : 40 * (B : ℝ) * (40 * B) * (40 * B) ≤ V := by
    exact mul_le_mul (mul_le_mul (he 0) (he 1) (by positivity) (sq_nonneg _))
      (he 2) (by positivity) (by positivity)
  have hn : (0 : ℝ) ≤ V := (by positivity : (0 : ℝ) ≤ 40 * B * (40 * B) * (40 * B)).trans hv
  apply detOK_of_complex
  · unfold V at hv
    linarith only [hb, hv, (by positivity : (0 : ℝ) ≤ (B : ℝ)^3)]
  · unfold V at hn
    linarith only [ha, hb, hn]

end RSF.RowCheck

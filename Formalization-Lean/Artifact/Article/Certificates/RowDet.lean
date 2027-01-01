import Artifact.Article.Certificates.RowCheck
import Artifact.Support.LinearAlgebra.DeterminantPerturbation

/-! # Transferring the Gaussian integer determinant checks to the actual rows -/

namespace RSF.RowCheck
open RSFBase.GaussianBounds

/-- Scaling all nine entries divides each term in the determinant by d³. -/
theorem det3_scaled (s : ℕ → ℕ → GaussianInt) (u : Fin 3 → ℕ) (d : ℕ) :
    (Matrix.of fun i j => scaled (s (u i) (u j)) d).det =
      scaled (det3 s (u 0) (u 1) (u 2)) (d ^ 3) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, scaled, det3, GaussianInt.toComplex_add, GaussianInt.toComplex_sub,
    GaussianInt.toComplex_mul, Nat.cast_pow, div_eq_mul_inv]
  ring

/-- The lower bound on the real part fixes the sign when taking square roots. -/
theorem detOK.scaled_bounds {s h : GaussianInt} (hd : detOK s h) :
    10000 ≤ (scaled h (B ^ 3)).re ∧
    ‖scaled s (B ^ 3)‖ ≤ 331 / 1000 * (scaled h (B ^ 3)).re := by
  obtain ⟨hl, hu⟩ := hd
  have hb : (0 : ℝ) < (B : ℝ) ^ 3 := by norm_num [B]
  have hlow : 10000 * (B : ℝ) ^ 3 ≤ (h.re : ℝ) := by exact_mod_cast hl
  have hpos : 0 ≤ (h.re : ℝ) := (mul_nonneg (by norm_num) hb.le).trans hlow
  have hsq : 1000 ^ 2 * (s.norm : ℝ) ≤ (331 * (h.re : ℝ)) ^ 2 := by exact_mod_cast hu
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq, ← mul_pow] at hsq
  have ht := le_of_sq_le_sq hsq (mul_nonneg (by norm_num) hpos)
  have hn : ‖(s : ℂ)‖ ≤ 331 / 1000 * (h.re : ℝ) := by linarith only [ht]
  rw [norm_scaled, scaled, Complex.div_natCast_re, ← GaussianInt.intCast_re,
    Nat.cast_pow, ← mul_div_assoc]
  exact ⟨(le_div_iff₀ hb).mpr hlow, div_le_div_of_nonneg_right hn hb.le⟩

/-- A certificate on the common integer grid suffices for any pair of true
matrices with the stated entrywise enclosures. -/
theorem det_bound (s h : ℕ → ℕ → GaussianInt) (u : Fin 3 → ℕ)
    (hd : detOK (det3 s (u 0) (u 1) (u 2)) (det3 h (u 0) (u 1) (u 2)))
    {S H : Matrix (Fin 3) (Fin 3) ℂ}
    (hs : ∀ i j, ‖S i j - scaled (s (u i) (u j)) B‖ ≤ 1 / 10 ^ 6 ∧
      ‖scaled (s (u i) (u j)) B‖ ≤ 300)
    (hh : ∀ i j, ‖H i j - scaled (h (u i) (u j)) B‖ ≤ 1 / 10 ^ 6 ∧
      ‖scaled (h (u i) (u j)) B‖ ≤ 300) :
    ‖S.det‖ / H.det.re < 5183 / 15625 := by
  have hc := hd.scaled_bounds
  rw [← det3_scaled s u, ← det3_scaled h u] at hc
  exact RSFBase.det3_ratio_bound
    (s := Matrix.of fun i j => scaled (s (u i) (u j)) B)
    (h := Matrix.of fun i j => scaled (h (u i) (u j)) B)
    (fun i j => (hs i j).1) (fun i j => (hh i j).1)
    (fun i j => (hs i j).2) (fun i j => (hh i j).2) hc.1 hc.2

end RSF.RowCheck

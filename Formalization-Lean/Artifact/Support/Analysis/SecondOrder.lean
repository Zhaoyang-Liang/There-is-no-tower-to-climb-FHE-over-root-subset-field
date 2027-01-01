import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! # First-order Taylor remainder on a unit line segment -/

namespace RSFBase

/-- By two applications of Rolle's theorem, requiring only the indicated derivatives. -/
theorem segment_remainder (f g h : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, f 1 - f 0 - g 0 = h t / 2 := by
  let c := f 1 - f 0 - g 0
  let u := fun t => f t - f 0 - g 0 * t - c * (t * t)
  let v := fun t => g t - g 0 - c * (t + t)
  have hu (t) : HasDerivAt u (v t) t := by
    have h₀ := hasDerivAt_id' t
    simpa only [u, v, mul_one, one_mul, smul_eq_mul] using!
      (((hf t).sub_const (f 0)).sub (h₀.const_mul (g 0))).sub ((h₀.mul h₀).const_mul c)
  have hv (t) : HasDerivAt v (h t - c * (1 + 1)) t := by
    exact ((hg t).sub_const (g 0)).sub (((hasDerivAt_id' t).add (hasDerivAt_id' t)).const_mul c)
  obtain ⟨x, hx, h₁⟩ := exists_hasDerivAt_eq_zero (f := u) (f' := v) zero_lt_one
    (fun t _ => (hu t).continuousAt.continuousWithinAt)
    (by simp [u, c]) (fun t _ => hu t)
  obtain ⟨y, hy, h₂⟩ := exists_hasDerivAt_eq_zero (f := v) (f' := fun t => h t - c * (1+1))
    hx.1 (fun t _ => (hv t).continuousAt.continuousWithinAt)
    (by rw [h₁]; simp [v]) (fun t _ => hv t)
  refine ⟨y, ⟨hy.1, hy.2.trans hx.2⟩, ?_⟩
  unfold c at h₂
  linarith

end RSFBase

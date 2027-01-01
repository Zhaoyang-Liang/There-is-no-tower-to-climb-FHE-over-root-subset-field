import Artifact.Support.Probability.UniformTail.Normal

/-! # Scalar inequality for the Gaussian averaging step
Following Lemma 5 of He, Tkocz and Wyczesany, arXiv:2305.06235.
-/

noncomputable section
namespace RSFBase.UniformTail
open Real Set

theorem endpoints {F F' : ℝ → ℝ} {u v : ℝ} (h : u ≤ v)
    (hd : ∀ x ∈ Icc u v, HasDerivAt F (F' x) x)
    (hn : ∀ x ∈ Icc u v, 0 ≤ F' x) : F u ≤ F v := by
  have hc : ContinuousOn F (Icc u v) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) hc
    (f' := F') (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hn x (interior_subset hx))
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

private def gap (x : ℝ) :=
  -6*x/(1-x^2) - log (2*x^2-3*x+1) + log (2*x^2+3*x+1)

private theorem gap_deriv {x : ℝ} (hx : 0 ≤ x) (h : x < 1/2) :
    HasDerivAt gap (36*x^4/((1-x^2)^2*(1-4*x^2))) x := by
  have ha : 0 < 1-x^2 := by nlinarith
  have hb : 0 < 2*x^2-3*x+1 := by nlinarith
  have hc : 0 < 2*x^2+3*x+1 := by positivity
  have hd : 0 < 1-4*x^2 := by nlinarith
  have hi := hasDerivAt_id' x
  have hs := (hi.pow 2).const_mul 2
  have H := (((hi.const_mul (-6)).div ((hi.pow 2).const_sub 1) ha.ne').sub
    (((hs.sub (hi.const_mul 3)).add_const 1).log hb.ne')).add
    (((hs.add (hi.const_mul 3)).add_const 1).log hc.ne')
  convert! H using 1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hb' : x*(x*2-3)+1 ≠ 0 := by linarith
  have hd' : 1-x^2*4 ≠ 0 := by linarith
  field_simp [hb', hd']
  ring

theorem exp_diagonal {b : ℝ} (hb : 0 ≤ b) (h₁ : b < 1) :
    2*b^2 - 3*b + 1 ≤ exp (-6*b/(1-b^2)) * (2*b^2 + 3*b + 1) := by
  by_cases h : b < 1/2
  · have h' : 0 < 2*b^2-3*b+1 := by nlinarith
    have h'' : 0 < 2*b^2+3*b+1 := by positivity
    have hg := endpoints (F := gap) (F' := fun x => 36*x^4/((1-x^2)^2*(1-4*x^2)))
      hb (fun x hx => gap_deriv hx.1 (hx.2.trans_lt h)) (fun x hx => by
        have hl : 0 < 1-4*x^2 := by nlinarith [hx.1,hx.2]
        positivity)
    simp only [gap, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, zero_div, zero_add,
      log_one, add_zero] at hg
    apply (log_le_log_iff h' (mul_pos (exp_pos _) h'')).mp
    rw [log_mul (exp_pos _).ne' h''.ne', log_exp]
    linarith
  · exact le_trans (by nlinarith : 2*b^2-3*b+1 ≤ 0) (by positivity)

theorem exp_region {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    3*b^2-6*b+a^2+2 ≤ exp (-6*b/(1-a^2)) * (3*b^2+6*b+a^2+2) := by
  have hb₀ := ha.trans hab
  have hd : 0 < 1-b^2 := by nlinarith
  have he : 0 < 1-a^2 := by nlinarith
  have ht : exp (-6*b/(1-b^2)) ≤ exp (-6*b/(1-a^2)) := by
    rw [exp_le_exp, div_le_div_iff₀ hd he]
    exact mul_le_mul_of_nonpos_left (by nlinarith) (by linarith)
  have hx := exp_diagonal hb₀ hb
  have hu : exp (-6*b/(1-b^2)) ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
  have hs := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ b^2-a^2 by nlinarith)
  linarith

end RSFBase.UniformTail

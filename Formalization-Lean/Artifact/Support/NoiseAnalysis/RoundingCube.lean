import Artifact.Support.NoiseAnalysis.Moments

/-! # The worst error of a complex row on the real rounding cube -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open Set

variable {I : Type*} [Fintype I]

def halfCube (I : Type*) := Icc (fun _ : I => (-1/2:ℝ)) (fun _ : I => (1/2:ℝ))

omit [Fintype I] in
theorem mem_halfCube {x : I → ℝ} : x ∈ halfCube I ↔ ∀ i, |x i| ≤ 1/2 := by
  simp only [halfCube, mem_Icc, Pi.le_def, abs_le, neg_div, forall_and]

def peak (a : I → ℂ) := sSup ((fun x => ‖project a x‖) '' halfCube I)

theorem peak_attained (a : I → ℂ) :
    IsGreatest ((fun x => ‖project a x‖) '' halfCube I) (peak a) := by
  have hc : IsCompact (halfCube I) := isCompact_Icc
  have hn : (halfCube I).Nonempty :=
    ⟨fun _ => 0, mem_halfCube.mpr fun _ => by norm_num⟩
  have h : Continuous (fun x => ‖project a x‖) := by unfold project; fun_prop
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hn h.continuousOn
  have hg : IsGreatest ((fun x => ‖project a x‖) '' halfCube I) ‖project a x‖ := by
    refine ⟨⟨x,hx,rfl⟩, ?_⟩
    rintro y ⟨u,hu,rfl⟩
    exact hm hu
  rw [peak, hg.csSup_eq]
  exact hg

theorem le_peak (a : I → ℂ) {x} (hx : x ∈ halfCube I) : ‖project a x‖ ≤ peak a :=
  (peak_attained a).2 ⟨x,hx,rfl⟩

theorem peak_nonneg (a : I → ℂ) : 0 ≤ peak a :=
  (norm_nonneg _).trans (le_peak a (x := 0) (mem_halfCube.mpr fun _ => by simp))

private def halfSign (x : ℝ) := if 0 ≤ x then (1/2:ℝ) else -1/2
private theorem halfSign_abs (x : ℝ) : |halfSign x| ≤ 1/2 := by
  unfold halfSign; split <;> norm_num

private theorem halfSign_mul (x : ℝ) : x * halfSign x = |x|/2 := by
  unfold halfSign
  split
  next h => rw [abs_of_nonneg h]; ring
  next h => rw [abs_of_neg (not_le.mp h)]; ring

theorem peak_l1 (a : I → ℂ) :
    (∑ i, ‖a i‖)/4 ≤ peak a ∧ peak a ≤ (∑ i, ‖a i‖)/2 := by
  constructor
  · have hr := (Complex.abs_re_le_norm _).trans (le_peak a (x := fun i => halfSign (a i).re)
      (mem_halfCube.mpr fun i => halfSign_abs _))
    have hi := (Complex.abs_im_le_norm _).trans (le_peak a (x := fun i => halfSign (a i).im)
      (mem_halfCube.mpr fun i => halfSign_abs _))
    simp only [project, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, halfSign_mul,
      ← Finset.sum_div] at hr hi
    have hx := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Complex.norm_le_abs_re_add_abs_im (a i))
    rw [Finset.sum_add_distrib] at hx
    linarith [(le_abs_self _).trans hr, (le_abs_self _).trans hi]
  · obtain ⟨x,hx,he⟩ := (peak_attained a).1
    rw [← he, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (mem_halfCube.mp hx i) (norm_nonneg _)

theorem scaled_peak {p l C : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l) (hc : 0 < C)
    (a : I → ℂ) (he : l * √(Fintype.card I:ℝ) ≤ p * √(∑ i, ‖a i‖^2))
    (hb : ∀ i, p * ‖a i‖ ≤ C) :
    l^2/(4*C) * (Fintype.card I:ℝ) ≤ p * peak a ∧
      p * peak a ≤ C/2 * (Fintype.card I:ℝ) := by
  obtain ⟨h₁,h₂⟩ := peak_l1 a
  constructor
  · have hs := pow_le_pow_left₀ (by positivity) he 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hs
    have ha : p^2 * (∑ i, ‖a i‖^2) ≤ C*p * ∑ i, ‖a i‖ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have hu := mul_le_mul_of_nonneg_right (hb i) (mul_nonneg hp (norm_nonneg (a i)))
        linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hd := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc.le hp)
    linarith
  · refine (mul_le_mul_of_nonneg_left h₂ hp).trans ?_
    rw [← mul_div_assoc, Finset.mul_sum]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith

end RSFBase.NoiseAnalysis

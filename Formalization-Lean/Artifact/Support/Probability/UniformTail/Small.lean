import Artifact.Support.Probability.UniformTail.Quantile
import Artifact.Support.Probability.UniformTail.Tangents

/-! # Gaussian comparison in the range 0 ≤ t ≤ 1

Only symmetry, the translate inequality, regularity on the positive
support and a second-moment bound enter this part of the argument.
-/

noncomputable section
namespace RSFBase.UniformTail
open MeasureTheory Set Real

variable {f : ℝ → ℝ} {a b p q t : ℝ}

theorem Shape.chord (hf : Shape f) (ha : 0 ≤ a) (hl : a ≤ t) (hu : t ≤ b)
    (h₁ : p ≤ mass f a) (h₂ : q ≤ mass f b) :
    (b-t)*p + (t-a)*q ≤ (b-a)*mass f t := by
  have h₃ := intervalIntegral.integral_mono_on (μ := volume) hl
    (intervalIntegrable_const (c := f t)) (hf.int _ _)
    (fun x hx => hf.anti (ha.trans hx.1) hx.2)
  have h₄ := intervalIntegral.integral_mono_on (μ := volume) hu
    (hf.int _ _) (intervalIntegrable_const (c := f t))
    (fun x hx => hf.anti (ha.trans hl) hx.1)
  rw [← mass_sub hf.int, intervalIntegral.integral_const, smul_eq_mul] at h₃ h₄
  have h₅ := mul_le_mul_of_nonneg_left (h₃.trans (sub_le_sub_left h₁ _))
    (sub_nonneg.mpr hu)
  have h₆ := mul_le_mul_of_nonneg_left ((sub_le_sub_right h₂ _).trans h₄)
    (sub_nonneg.mpr hl)
  linarith

theorem Shape.small (hf : Shape f) (hb : 0 < b) (hm : mass f b = 1) (hs : second f b ≤ 1/3)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : cap t ≤ mass f t := by
  have h₀ := hf.mass_node (by norm_num) hb hm hs prefix_0 (by norm_num) (by norm_num) le_rfl
  have h₁ := hf.mass_node (by norm_num) hb hm hs prefix_1 (by norm_num) (by norm_num) (by norm_num)
  have h₂ := hf.mass_node (by norm_num) hb hm hs prefix_2 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total t (3/4) with h | h
  · have hz : 0 ≤ mass f 0 := by simp [mass]
    exact le_of_mul_le_mul_left ((chord_0 ht h).trans (hf.chord le_rfl ht h hz h₀)) (by norm_num)
  rcases le_total t (92/100) with h' | h'
  · exact le_of_mul_le_mul_left ((chord_1 h h').trans (hf.chord (by norm_num) h h' h₀ h₁))
      (by norm_num)
  · exact le_of_mul_le_mul_left ((chord_2 h' ht').trans (hf.chord (by norm_num) h' ht' h₁ h₂))
      (by norm_num)

end RSFBase.UniformTail

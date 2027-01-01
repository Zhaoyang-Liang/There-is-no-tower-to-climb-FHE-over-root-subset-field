import Artifact.Support.NoiseAnalysis.QuadraticMGF
import Artifact.Support.NoiseAnalysis.IndependentMoments

/-! # A bias-sensitive tail bound, optimized over the admissible tilts -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open ProbabilityTheory MeasureTheory Real
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℂ} {H : PlaneForm}

def quadraticBound (H : PlaneForm) (b : ℂ) (r t : ℝ) :=
  exp (-t * r^2 + t * (H.shifted t).inverseForm b.re b.im) / √(H.shifted t).determinant

def quadraticInf (H : PlaneForm) (b : ℂ) (r : ℝ) :=
  sInf {q : ℝ | ∃ t : ℝ, 0 ≤ t ∧ (H.shifted t).mat.PosDef ∧ q = quadraticBound H b r t}

theorem PlanarMGF.quadratic_tail (h : PlanarMGF μ Z H) (hz : Measurable Z)
    (hn : ∀ x y, 0 ≤ H.eval x y) (b : ℂ) {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hp : (H.shifted t).mat.PosDef) :
    μ.real {ω | r < ‖b + Z ω‖} ≤ quadraticBound H b r t := by
  let f := fun ω => ENNReal.ofReal (π * exp (t * ‖b + Z ω‖ ^ 2))
  let c := π * exp (t*r^2)
  have hc : 0 < c := by unfold c; positivity
  have hf : Measurable f := by unfold f; fun_prop
  have hmo : {ω | r < ‖b + Z ω‖} ⊆ {ω | ENNReal.ofReal c ≤ f ω} := by
    intro ω hω
    have hi : r < ‖b + Z ω‖ := hω
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hi.le 2) ht)) pi_pos.le)
  have hb := (mul_le_mul_of_nonneg_left (measure_mono (μ := μ) hmo) (bot_le : 0 ≤ ENNReal.ofReal c)).trans
    ((mul_meas_ge_le_lintegral hf (ENNReal.ofReal c)).trans (h.exponential hz hn b ht hp))
  have hreal : c * μ.real {ω | r < ‖b + Z ω‖} ≤
      π / √(H.shifted t).determinant * exp (t * (H.shifted t).inverseForm b.re b.im) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rwa [ENNReal.ofReal_mul hc.le, ofReal_measureReal]
  rw [← mul_le_mul_iff_right₀ hc]
  refine hreal.trans_eq ?_
  unfold c quadraticBound
  rw [neg_mul, exp_add, exp_neg]
  field_simp

theorem PlanarMGF.quadratic_inf (h : PlanarMGF μ Z H) (hz : Measurable Z)
    (hn : ∀ x y, 0 ≤ H.eval x y) (b : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r < ‖b + Z ω‖} ≤ quadraticInf H b r := by
  have h₀ : (H.shifted 0).mat.PosDef := by
    rw [PlaneForm.shifted_mat, mul_zero, zero_smul, sub_zero]
    exact Matrix.PosDef.one
  apply le_csInf
  · exact ⟨_, 0, le_rfl, h₀, rfl⟩
  · rintro _ ⟨t,ht,hp,rfl⟩
    exact h.quadratic_tail hz hn b hr ht hp

theorem SubgaussianRows.quadratic {I : Type*} [Fintype I]
    {X : Ω → I → ℝ} {S : Matrix I I ℝ} (h : SubgaussianRows μ X S)
    (hs : S.PosSemidef) (hx : Measurable X) (a : I → ℂ) (b : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r < ‖b + project a (X ω)‖} ≤ quadraticInf (planeProxy a S) b r :=
  PlanarMGF.quadratic_inf (h.plane hs a) ((project_measurable a).comp hx)
    (planeProxy_nonneg a hs) b hr

end RSFBase.NoiseAnalysis

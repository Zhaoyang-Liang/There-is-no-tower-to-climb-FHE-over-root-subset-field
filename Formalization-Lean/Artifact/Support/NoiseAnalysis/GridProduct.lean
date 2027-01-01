import Artifact.Support.NoiseAnalysis.GridLaw
import Mathlib.Probability.Distributions.Uniform

/-! # Coordinate laws of a uniform residue vector -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {I Ω : Type*} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]
    [MeasurableSpace Ω] {μ : Measure Ω}

theorem uniform_product :
    (PMF.uniformOfFintype (I → Fin q)).toMeasure =
      Measure.pi (fun _ : I => (PMF.uniformOfFintype (Fin q)).toMeasure) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.pi_singleton]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.inv_pow]

theorem uniform_vector [IsProbabilityMeasure μ] {Y : Ω → I → Fin q}
    (hy : MeasurePreserving Y μ (PMF.uniformOfFintype _).toMeasure) :
    iIndepFun (fun i ω => midpoint (Y ω i)) μ ∧
      ∀ i, GridLaw μ q (fun ω => midpoint (Y ω i)) := by
  rw [uniform_product] at hy
  have he (i : I) : MeasurePreserving (fun ω => Y ω i) μ
      (PMF.uniformOfFintype (Fin q)).toMeasure :=
    (measurePreserving_eval _ i).comp hy
  have hi : iIndepFun (fun i ω => Y ω i) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (he i).measurable.aemeasurable)).mpr
    simp_rw [(he _).map_eq]
    exact hy.map_eq
  refine ⟨hi.comp (fun _ => midpoint) (fun _ => measurable_of_finite _), fun i => ?_⟩
  have hm (a : Fin q) : MeasurableSet {ω | Y ω i = a} :=
    (he i).measurable (measurableSet_singleton a)
  refine GridLaw.of_uniform hm (fun a => ?_)
  have ha := (he i).measure_preimage (measurableSet_singleton a).nullMeasurableSet
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_fin] at ha
  rw [Measure.real_def, show μ {ω | Y ω i = a} = _ from ha]
  simp [one_div]

end RSFBase.NoiseAnalysis

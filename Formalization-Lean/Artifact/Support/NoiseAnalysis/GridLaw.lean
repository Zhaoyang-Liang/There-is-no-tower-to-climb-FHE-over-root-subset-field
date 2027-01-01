import Artifact.Support.Probability.CenteredGrid
import Artifact.Support.NoiseAnalysis.Adaptive

/-! # Centered uniform residues as real noise sources

The scalar law can be used independently of a joint distribution.
Independence is required only for the vector conclusions below.
-/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ} {X : Ω → ℝ}

def GridLaw (μ : Measure Ω) (p : ℕ) (X : Ω → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Integrable (fun ω => f (X ω)) μ ∧
    ∫ ω, f (X ω) ∂μ = ∑ i : Fin p, uniformWeight i * f (midpoint i)

theorem GridLaw.of_uniform [IsFiniteMeasure μ] {Y : Ω → Fin p}
    (hm : ∀ i, MeasurableSet {ω | Y ω = i})
    (hu : ∀ i, μ.real {ω | Y ω = i} = 1 / (p:ℝ)) :
    GridLaw μ p (fun ω => midpoint (Y ω)) := by
  intro f
  let g (i : Fin p) := Set.indicator {ω | Y ω = i} (fun _ => f (midpoint i))
  have he : (fun ω => f (midpoint (Y ω))) = fun ω => ∑ i, g i ω := by
    funext ω
    rw [Finset.sum_eq_single (Y ω)]
    · simp [g]
    · intro i _ hi
      simp [g, Ne.symm hi]
    · simp
  have hi (i : Fin p) : Integrable (g i) μ := (integrable_const _).indicator (hm i)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ => by
    unfold g
    rw [integral_indicator (hm i), setIntegral_const, hu]
    rfl

theorem GridLaw.neg (h : GridLaw μ p X) : GridLaw μ p (fun ω => -X ω) := by
  intro f
  obtain ⟨hi, he⟩ := h (fun x => f (-x))
  exact ⟨hi, he.trans (Fintype.sum_equiv Fin.revPerm _ _ fun i => by
    simp [uniformWeight, midpoint_rev])⟩

theorem GridLaw.mean (h : GridLaw μ p X) : ∫ ω, X ω ∂μ = 0 := by
  have he := (h.neg id).2.trans (h id).2.symm
  simp only [id, integral_neg] at he
  linarith

theorem GridLaw.second (hp : 0 < p) (h : GridLaw μ p X) :
    ∫ ω, X ω ^ 2 ∂μ = gridVariance p :=
  (h (fun x => x^2)).2.trans (midpoint_second hp)

theorem GridLaw.memLp (h : GridLaw μ p X) : MemLp X 2 μ :=
  (memLp_two_iff_integrable_sq_norm (h id).1.aestronglyMeasurable).mpr
    (h (fun x => ‖x‖^2)).1

theorem GridLaw.subgaussian (hp : 0 < p) (h : GridLaw μ p X)
    {v : ℝ} (hv : gridVariance p ≤ v) : HasSubgaussianMGF X v.toNNReal μ := by
  refine ⟨fun t => (h (fun x => Real.exp (t*x))).1, fun t => ?_⟩
  rw [mgf, (h (fun x => Real.exp (t*x))).2, midpoint_exp,
    Real.coe_toNNReal _ ((gridVariance_nonneg hp).trans hv)]
  exact (even_to_mgf (midpoint_moments hp) t).trans
    (Real.exp_le_exp.mpr (by gcongr))

theorem gridVariance_le (p : ℕ) : gridVariance p ≤ 1/12 := by
  unfold gridVariance
  gcongr
  exact sub_le_self _ (by positivity)

variable [Fintype I] {Y : I → Ω → ℝ}

theorem IsotropicMGF.of_independent (h : iIndepFun Y μ) {v : ℝ} (hv : 0 ≤ v)
    (hs : ∀ i, HasSubgaussianMGF (Y i) v.toNNReal μ) :
    IsotropicMGF μ (fun ω i => Y i ω) v := by
  intro u
  have hd := h.comp (fun i x => u i * x) (fun i => measurable_const.mul measurable_id)
  let w : I → ℝ≥0 := fun i => ⟨u i ^ 2, sq_nonneg _⟩ * v.toNNReal
  have he : (v * ∑ i, u i ^ 2).toNNReal = ∑ i, w i := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change v * u i ^ 2 = u i ^ 2 * (v.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hv, mul_comm]
  rw [he]
  exact HasSubgaussianMGF.sum_of_iIndepFun hd (c := w) (fun i _ => (hs i).const_mul _)

theorem grid_isotropic (hp : 0 < p) (hi : iIndepFun Y μ) (h : ∀ i, GridLaw μ p (Y i))
    {v : ℝ} (hv : gridVariance p ≤ v) : IsotropicMGF μ (fun ω i => Y i ω) v :=
  .of_independent hi ((gridVariance_nonneg hp).trans hv) (fun i => (h i).subgaussian hp hv)

theorem grid_project_second (hp : 0 < p) (hi : iIndepFun Y μ) (h : ∀ i, GridLaw μ p (Y i))
    (a : I → ℂ) :
    ∫ ω, ‖project a (fun i => Y i ω)‖ ^ 2 ∂μ = gridVariance p * ∑ i, ‖a i‖ ^ 2 := by
  classical
  refine project_isotropic (Y := fun ω i => Y i ω) a (fun i => (h i).memLp)
    (fun i => (h i).mean) (fun i j => ?_)
  by_cases hij : i = j
  · subst j
    simp only [diagonal_apply_eq, covariance, (h i).mean, sub_zero, ← sq]
    exact (h i).second hp
  · rw [diagonal_apply_ne _ hij]
    exact (hi.indepFun hij).covariance_eq_zero (h i).memLp (h j).memLp

end RSFBase.NoiseAnalysis

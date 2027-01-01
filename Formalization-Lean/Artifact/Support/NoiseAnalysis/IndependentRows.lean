import Artifact.Support.NoiseAnalysis.Subgaussian

/-! # Linear forms of independent blocks with scalar subgaussian proxies -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype I]

def IsotropicMGF (μ : Measure Ω) (X : Ω → I → ℝ) (v : ℝ) : Prop :=
  ∀ u : I → ℝ, HasSubgaussianMGF (fun ω => u ⬝ᵥ X ω) (v * ∑ i, u i ^ 2).toNNReal μ

theorem quad_diagonal [DecidableEq I] (v u : I → ℝ) :
    quad (diagonal v) u = ∑ i, v i * u i ^ 2 := by
  rw [quad, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

theorem IsotropicMGF.of_exp {X : Ω → I → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hi : ∀ u : I → ℝ, Integrable (fun ω => Real.exp (u ⬝ᵥ X ω)) μ)
    (hb : ∀ u : I → ℝ, ∫ ω, Real.exp (u ⬝ᵥ X ω) ∂μ ≤ Real.exp (v * (∑ i, u i ^ 2) / 2)) :
    IsotropicMGF μ X v := by
  classical
  have hd : (diagonal (fun _ : I => v)).PosSemidef := .diagonal (fun _ => hv)
  have hs := SubgaussianRows.of_exp hd hi
    (fun u => by rw [quad_diagonal, ← Finset.mul_sum]; exact hb u)
  intro u
  simpa only [quad_diagonal, ← Finset.mul_sum] using hs u

theorem IsotropicMGF.bounded [IsProbabilityMeasure μ] {Y : I → Ω → ℝ}
    (h : iIndepFun Y μ) (hm : ∀ i, AEMeasurable (Y i) μ) (hc : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    {B : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ B) :
    IsotropicMGF μ (fun ω i => Y i ω) (B ^ 2) := by
  intro u
  let c := (‖B - -B‖₊ / 2) ^ 2
  have hc' : (c:ℝ) = B ^ 2 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
      NNReal.coe_ofNat, div_pow, sq_abs]
    ring
  have hs (i : I) : HasSubgaussianMGF (Y i) c μ :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm i)
      ((hb i).mono fun _ hi => abs_le.mp hi) (hc i)
  have hd := h.comp (fun i x => u i * x) (fun i => measurable_const.mul measurable_id)
  let v : I → ℝ≥0 := fun i => ⟨u i ^ 2, sq_nonneg _⟩ * c
  have he : (B ^ 2 * ∑ i, u i ^ 2).toNNReal = ∑ i, v i := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change B ^ 2 * u i ^ 2 = u i ^ 2 * (c : ℝ)
      rw [hc', mul_comm]
  rw [he]
  exact HasSubgaussianMGF.sum_of_iIndepFun hd (c := v) (fun i _ => (hs i).const_mul _)

variable [Fintype J] {Y : J → Ω → I → ℝ} {v : J → ℝ}

theorem independent_dot (h : iIndepFun Y μ) (hv : ∀ j, 0 ≤ v j)
    (hs : ∀ j, IsotropicMGF μ (Y j) (v j)) (u : J → I → ℝ) :
    HasSubgaussianMGF (fun ω => ∑ j, u j ⬝ᵥ Y j ω) (∑ j, v j * ∑ i, u j i ^ 2).toNNReal μ := by
  have hd := h.comp (fun j x => u j ⬝ᵥ x) (fun j => Finset.measurable_fun_sum _
    fun i _ => measurable_const.mul (measurable_pi_apply i))
  let w := fun j => v j * ∑ i, u j i ^ 2
  have hn (j) : 0 ≤ w j := mul_nonneg (hv j) (by positivity)
  have he : (∑ j, w j).toNNReal = ∑ j, (w j).toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => hn j), NNReal.coe_sum]
    exact Finset.sum_congr rfl fun j _ => (Real.coe_toNNReal _ (hn j)).symm
  change HasSubgaussianMGF _ (∑ j, w j).toNNReal μ
  rw [he]
  exact HasSubgaussianMGF.sum_of_iIndepFun hd (c := fun j => (w j).toNNReal)
    (fun j _ => hs j (u j))

theorem independent_real_tail [IsFiniteMeasure μ] (h : iIndepFun Y μ) (hv : ∀ j, 0 ≤ v j)
    (hs : ∀ j, IsotropicMGF μ (Y j) (v j)) (u : J → I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < |∑ j, u j ⬝ᵥ Y j ω|} ≤ gaussianTail 2 (∑ j, v j * ∑ i, u j i ^ 2) t :=
  subgaussian_abs (independent_dot h hv hs u)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (by positivity)) ht

theorem rowQuadratic_diagonal [DecidableEq I] (a : I → ℂ) (v : I → ℝ) :
    rowQuadratic a (diagonal v) = ∑ i, v i * ‖a i‖ ^ 2 := by
  rw [rowQuadratic_parts, quad_diagonal, quad_diagonal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem independent_complex_tail [IsFiniteMeasure μ] (h : iIndepFun Y μ) (hv : ∀ j, 0 ≤ v j)
    (hs : ∀ j, IsotropicMGF μ (Y j) (v j)) (a : J → I → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < ‖∑ j, project (a j) (Y j ω)‖} ≤
      gaussianTail 4 (∑ j, v j * ∑ i, ‖a j i‖ ^ 2) t := by
  classical
  let V := fun p : J × I => v p.1
  let Z := fun ω (p : J × I) => Y p.1 ω p.2
  have hd : (diagonal V).PosSemidef := .diagonal (fun p => hv p.1)
  have hb : SubgaussianRows μ Z (diagonal V) := by
    intro u
    rw [quad_diagonal, Fintype.sum_prod_type]
    simpa only [dotProduct, Fintype.sum_prod_type, Finset.mul_sum, V, Z] using
      independent_dot h hv hs (fun j i => u (j, i))
  have hc := hb.complex_tail hd (fun p => a p.1 p.2) ht
  simpa only [project, rowQuadratic_diagonal, Fintype.sum_prod_type, Finset.mul_sum, V, Z] using hc

end RSFBase.NoiseAnalysis

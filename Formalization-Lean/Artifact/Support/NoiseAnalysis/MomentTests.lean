import Artifact.Support.NoiseAnalysis.FirstFailure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Moment bounds for possibly dependent tests along a path -/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The expectation with an indicator, not divided by the mass of G. -/
def restrictedSecond (μ : Measure Ω) (G : Set Ω) (Z : Ω → E) :=
  ∫ ω, G.indicator (fun x => ‖Z x‖ ^ 2) ω ∂μ

theorem markov_on (G : Set Ω) (Z : Ω → E)
    (h : Integrable (G.indicator fun ω => ‖Z ω‖ ^ 2) μ) {t : ℝ} (ht : 0 < t) :
    μ.real (G ∩ {ω | t ≤ ‖Z ω‖}) ≤ restrictedSecond μ G Z / t ^ 2 := by
  rw [le_div_iff₀ (by positivity : 0 < t ^ 2), mul_comm]
  have hn : 0 ≤ᵐ[μ] (G.indicator fun ω => ‖Z ω‖ ^ 2) :=
    Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top μ _))
    (sq_nonneg _)) (mul_meas_ge_le_integral_of_nonneg hn h (t ^ 2))
  rintro ω ⟨hg, hw⟩
  simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hg]
  exact pow_le_pow_left₀ ht.le hw 2

theorem all_moment_tests {I : Type*} (D : Finset I) (G : Set Ω) (e : I → Ω → E)
    (hi : ∀ i ∈ D, Integrable (G.indicator fun ω => ‖e i ω‖ ^ 2) μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real (G ∩ {ω | ∃ i ∈ D, t < ‖e i ω‖}) ≤
      (∑ i ∈ D, restrictedSecond μ G (e i)) / t ^ 2 := by
  let f := fun i => G ∩ {ω | t ≤ ‖e i ω‖}
  rw [Finset.sum_div]
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le D f).trans (Finset.sum_le_sum fun i hi' =>
      markov_on _ _ (hi i hi') ht))
  rintro ω ⟨hG, i, hi', h⟩
  exact Set.mem_iUnion₂.mpr ⟨i, hi', hG, h.le⟩

/-- Any center works. With the conditional mean this is the conditional variance. -/
def conditionalSquare (μ : Measure Ω) (G : Set Ω) (Z : Ω → E) (m : E) :=
  restrictedSecond μ G (fun ω => Z ω - m) / μ.real G

theorem centered_test (G : Set Ω) (Z : Ω → E) (m : E) {L : ℝ}
    (hG : 0 < μ.real G) (hm : ‖m‖ < L)
    (hi : Integrable (G.indicator fun ω => ‖Z ω - m‖ ^ 2) μ) :
    μ.real (G ∩ {ω | L ≤ ‖Z ω‖}) ≤
      μ.real G * min 1 (conditionalSquare μ G Z m / (L - ‖m‖) ^ 2) := by
  rw [mul_min_of_nonneg _ _ hG.le, mul_one, conditionalSquare, ← mul_div_assoc,
    mul_div_cancel₀ _ hG.ne']
  refine le_min (measureReal_mono Set.inter_subset_left) ?_
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (markov_on G (fun ω => Z ω - m) hi (sub_pos.mpr hm))
  rintro ω ⟨hg, hw⟩
  exact ⟨hg, sub_le_iff_le_add.mpr (le_trans hw (norm_le_norm_sub_add (Z ω) m))⟩

theorem scalar_tests (Z : ℕ → Ω → E) (L : ℕ → ℝ) (m : ℕ → E) (n : ℕ)
    (hm : ∀ i < n, 0 < μ.real (passed Set.univ (fun j => {ω | L j ≤ ‖Z j ω‖}) i) →
      ‖m i‖ < L i)
    (hi : ∀ i < n, let G := passed Set.univ (fun j => {ω | L j ≤ ‖Z j ω‖}) i
                   0 < μ.real G → Integrable (G.indicator fun ω => ‖Z i ω - m i‖ ^ 2) μ) :
    let G := passed Set.univ (fun j => {ω | L j ≤ ‖Z j ω‖})
    μ.real {ω | ∃ i < n, L i ≤ ‖Z i ω‖} ≤
      ∑ i ∈ Finset.range n, μ.real (G i) *
        min 1 (conditionalSquare μ (G i) (Z i) (m i) / (L i - ‖m i‖) ^ 2) := by
  intro G
  have h := first_failure (μ := μ) Set.univ (fun j => {ω | L j ≤ ‖Z j ω‖}) n
    (δ := 0) (by simp)
  rw [zero_add] at h
  refine h.trans (Finset.sum_le_sum fun i hi' => ?_)
  have hin := Finset.mem_range.mp hi'
  rcases (measureReal_nonneg (μ := μ) (s := G i)).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact (measureReal_mono Set.inter_subset_left).trans_eq hz.symm
  · exact centered_test _ _ _ hp (hm i hin hp) (hi i hin hp)

end RSFBase.NoiseAnalysis

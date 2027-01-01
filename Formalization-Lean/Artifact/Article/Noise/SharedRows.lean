import Artifact.Support.NoiseAnalysis.Shared

/-! # Shared rows under a fixed law, including a fixed conditional law (L37, L42, U23) -/

noncomputable section
namespace RSF
open RSFBase.NoiseAnalysis MeasureTheory ProbabilityTheory Matrix

variable {Ω I J D K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] [Fintype J] [Fintype D] [DecidableEq I]
    {Y : J → Ω → I → ℝ} {τ : J → ℝ}

theorem multiplier_secondMoment (a : I → ℂ) (d : J → ℂ) (h : iIndepFun Y μ)
    (hz : ∀ j i, MemLp (fun ω => Y j ω i) 2 μ) (hc : ∀ j i, ∫ ω, Y j ω i ∂μ = 0)
    {σ : ℝ} (hv : ∀ j i k, covariance (fun ω => Y j ω i) (fun ω => Y j ω k) μ =
      if i = k then σ ^ 2 else 0) :
    ∫ ω, ‖∑ j, d j * project a (Y j ω)‖ ^ 2 ∂μ =
      σ ^ 2 * (∑ i, ‖a i‖ ^ 2) * ∑ j, ‖d j‖ ^ 2 := by
  have he := independent_isotropic (fun j i => d j * a i) h hz hc (τ := fun _ => σ) hv
  simp only [project, norm_mul, mul_pow, ← Finset.mul_sum, mul_assoc] at he ⊢
  rw [he]
  simp only [← Finset.sum_mul]
  ring

variable {L : D → Type*} [∀ l, Fintype (L l)]
    (P : ∀ l, Matrix K (L l) ℂ) (B : ∀ l, J → Matrix (L l) I ℂ)

/-- Collect the contributions of a row before taking the conditional second moment. -/
theorem shared_secondMoment (k : K) (h : iIndepFun Y μ)
    (hz : ∀ j i, MemLp (fun ω => Y j ω i) 2 μ) (hc : ∀ j i, ∫ ω, Y j ω i ∂μ = 0)
    (hv : ∀ j i r, covariance (fun ω => Y j ω i) (fun ω => Y j ω r) μ =
      if i = r then τ j ^ 2 else 0) :
    ∫ ω, ‖∑ l, ∑ j, (P l *ᵥ (B l j *ᵥ fun i => (Y j ω i : ℂ))) k‖ ^ 2 ∂μ =
      ∑ j, τ j ^ 2 * ∑ i, ‖collected P B k j i‖ ^ 2 := by
  simp_rw [show ∀ ω, (∑ l, ∑ j, (P l *ᵥ (B l j *ᵥ fun i => (Y j ω i : ℂ))) k) =
    ∑ j, project (collected P B k j) (Y j ω) from fun ω =>
      collect_sources P B k (fun j => Y j ω)]
  exact independent_isotropic _ h hz hc hv

omit [DecidableEq I] in
theorem shared_tail (k : K) (h : iIndepFun Y μ) {v : J → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hs : ∀ j, IsotropicMGF μ (Y j) (v j)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < ‖∑ l, ∑ j, (P l *ᵥ (B l j *ᵥ fun i => (Y j ω i : ℂ))) k‖} ≤
      gaussianTail 4 (∑ j, v j * ∑ i, ‖collected P B k j i‖ ^ 2) t := by
  simp_rw [show ∀ ω, (∑ l, ∑ j, (P l *ᵥ (B l j *ᵥ fun i => (Y j ω i : ℂ))) k) =
    ∑ j, project (collected P B k j) (Y j ω) from fun ω =>
      collect_sources P B k (fun j => Y j ω)]
  exact independent_complex_tail h hv hs _ ht

omit [IsProbabilityMeasure μ] in
theorem sparse_slot_moment (a : I → ℂ) {X : Ω → I → ℝ} (σ : ℝ)
    (hz : ∀ i, MemLp (fun ω => X ω i) 2 μ) (hc : ∀ i, ∫ ω, X ω i ∂μ = 0)
    (hv : ∀ i k, covariance (fun ω => X ω i) (fun ω => X ω k) μ =
      diagonal (fun _ => σ ^ 2) i k)
    (s : Finset I) {n : ℕ} {w : ℝ} (hn : s.card ≤ n)
    (hs : ∀ i ∉ s, a i = 0) (hw : ∀ i ∈ s, ‖a i‖ ≤ w) :
    (∫ ω, ‖project a (X ω)‖ ^ 2 ∂μ) ≤ n * w ^ 2 * σ ^ 2 := by
  rw [project_isotropic a hz hc hv, mul_comm]
  exact mul_le_mul_of_nonneg_right (sparse_row a s hn hs hw) (sq_nonneg _)

end RSF

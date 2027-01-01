import Artifact.Article.Encoding.RoundingSensitivity
import Artifact.Article.Fields.CyclicRootDistance

/-! # Sensitivity to local root spacing (he:basis-errors)

The two ratios have explicit k-only comparison constants.
Consecutive blocks may cross the cut in angular order.
-/

noncomputable section
namespace RSF.Sensitivity
open RSFBase RSFBase.NoiseAnalysis Set Matrix MeasureTheory ProbabilityTheory
open scoped Real

variable {k m : ℕ} {v : Fin m → ℂ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}

def sampling {I : Type*} [Fintype I] (μ : Measure Ω) (X : Ω → I → ℝ) (a : I → ℂ) :=
  √(∫ ω, ‖project a (X ω)‖^2 ∂μ)

theorem sampling_eq {I : Type*} [Fintype I] [DecidableEq I] {X : Ω → I → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (h₀ : ∀ i, ∫ ω, X ω i ∂μ = 0)
    (hc : ∀ i j, covariance (fun ω => X ω i) (fun ω => X ω j) μ =
      diagonal (fun _ => τ ^ 2) i j) (a : I → ℂ) :
    sampling μ X a = τ * √(∑ i, ‖a i‖^2) := by
  rw [sampling, project_isotropic a hX h₀ hc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le]

theorem sampling_order (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : Function.Injective v)
    (T : powersetCard (Fin m) k) {X : Ω → powersetCard (Fin m) k → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (h₀ : ∀ i, ∫ ω, X ω i ∂μ = 0)
    (hc : ∀ i j, covariance (fun ω => X ω i) (fun ω => X ω j) μ =
      diagonal (fun _ => τ ^ 2) i j) :
    let M := sampling μ X (monomialMatrix h v T)
    let S := sampling μ X (schurMatrix h v T)
    let t := τ * √(m.choose k:ℝ)
    (monoL k * t ≤ M ∧ M ≤ monoC k * t) ∧ S / M = rowRatio h v T ∧
      (schurL k / monoC k ≤ localDet v T * (S/M) ∧
        localDet v T * (S/M) ≤ schurC k * √(k.factorial:ℝ)) := by
  dsimp only
  rw [sampling_eq hτ hX h₀ hc, sampling_eq hτ hX h₀ hc, mul_div_mul_left _ _ hτ.ne']
  refine ⟨?_,rfl,scaled_rowRatio_bounds hm hev h hr hv T⟩
  rw [mul_left_comm (monoL k), mul_left_comm (monoC k)]
  exact ⟨mul_le_mul_of_nonneg_left (monomialMatrix_row_bounds hm hev h hr T).1 hτ.le,
    mul_le_mul_of_nonneg_left (monomialMatrix_row_bounds hm hev h hr T).2 hτ.le⟩

def cyclicBlock (T : powersetCard (Fin m) k) : Prop :=
  ∃ a : ℕ, ∀ i ∈ T.val, ∃ j < k, i.val = a+j ∨ i.val+m = a+j

theorem cyclicBlock_of_consecutive {T : powersetCard (Fin m) k} (ht : consecutive T) :
    cyclicBlock T := by
  obtain ⟨a,ha⟩ := ht
  refine ⟨a,fun i hi => ?_⟩
  obtain ⟨hl,hu⟩ := ha i hi
  exact ⟨i.val-a,by omega,Or.inl (by omega)⟩

theorem cyclicBlock_distance {T : powersetCard (Fin m) k} (ht : cyclicBlock T)
    (i j : Fin k) : cyclicDistance (powersetCard.ofFinEmbEquiv.symm T i)
      (powersetCard.ofFinEmbEquiv.symm T j) ≤ k := by
  obtain ⟨a,ha⟩ := ht
  let f := powersetCard.ofFinEmbEquiv.symm T
  have hx (l : Fin k) : ∃ j < k, (f l).val = a+j ∨ (f l).val + m = a+j :=
    ha _ ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (f l)).mp ⟨l,rfl⟩)
  obtain ⟨u,hu,hu'⟩ := hx i
  obtain ⟨w,hw,hw'⟩ := hx j
  change cyclicDistance (f i) (f j) ≤ k
  unfold cyclicDistance Nat.dist
  omega

/-- Convert either determinant-scaled comparison into the consecutive-root power law. -/
theorem cyclic_rate (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : ∀ i, sectorCenter m (v i) = indexedCenter i)
    {T : powersetCard (Fin m) k} (ht : cyclicBlock T) {l u t : ℝ} (hl : 0 ≤ l)
    (he : l ≤ localDet v T * t ∧ localDet v T * t ≤ u) :
    l / (16*k:ℝ)^k.choose 2 * (m:ℝ)^k.choose 2 ≤ t ∧
      t ≤ u / 2^k.choose 2 * (m:ℝ)^k.choose 2 := by
  have hinj := sector_labeling_injective hv
  have hmp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hkp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hp := nonneg_of_mul_nonneg_right (hl.trans he.1) (localDet_pos hinj T)
  have hd : localDet v T ≤ (16*k/m:ℝ)^k.choose 2 := by
    apply norm_det_vandermonde_le
    intro i j _
    refine (root_cyclic_distance hm hev v hr hv (powersetCard.ofFinEmbEquiv.symm T i)
      (powersetCard.ofFinEmbEquiv.symm T j)).2.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cyclicBlock_distance ht i j)) (by norm_num)) hmp.le
  have hs : (2/(m:ℝ))^k.choose 2 ≤ localDet v T :=
    le_norm_det_vandermonde (by positivity) fun i j hij =>
      root_separation hm (hr _) (hr _) (hinj.ne ((powersetCard.ofFinEmbEquiv.symm T).injective.ne hij.symm))
  have hlo := he.1.trans (mul_le_mul_of_nonneg_right hd hp)
  have hhi := (mul_le_mul_of_nonneg_right hs hp).trans he.2
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hlo
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hhi
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_comm t, mul_comm t]
  exact ⟨hlo,hhi⟩

theorem cyclic_errors (hm : 2 ≤ m) (hev : Even m) (hk : 2 ≤ k) (h : k ≤ m)
    (hr : ∀ i, v i ^ m - v i + 2 = 0) (hv : ∀ i, sectorCenter m (v i) = indexedCenter i)
    {T : powersetCard (Fin m) k} (ht : cyclicBlock T)
    {X : Ω → powersetCard (Fin m) k → ℝ} {τ Δ : ℝ} (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (h₀ : ∀ i, ∫ ω, X ω i ∂μ = 0)
    (hc : ∀ i j, covariance (fun ω => X ω i) (fun ω => X ω j) μ =
      diagonal (fun _ => τ ^ 2) i j) :
    let M := monomialMatrix h v T
    let S := schurMatrix h v T
    let r := k.choose 2
    let σ := sampling μ X S / sampling μ X M
    let e := error S Δ / error M Δ
    (schurL k / monoC k / (16*k:ℝ)^r * (m:ℝ)^r ≤ σ ∧
      σ ≤ schurC k * √(k.factorial:ℝ) / 2^r * (m:ℝ)^r) ∧
    (schurMin k / (monoC k/2) / (16*k:ℝ)^r * (m:ℝ)^r ≤ e ∧
      e ≤ schurC k/2 / monoMin k / 2^r * (m:ℝ)^r) := by
  have hi := sector_labeling_injective hv
  exact ⟨cyclic_rate hm hev hk hr hv ht (div_nonneg (schurL_pos k).le (monoC_pos k).le)
      (sampling_order hm hev h hr hi T hτ hX h₀ hc).2.2,
    cyclic_rate hm hev hk hr hv ht (div_nonneg (schurMin_pos k).le
      (div_nonneg (monoC_pos k).le (by norm_num))) (rounding_order hm hev h hr hi T hΔ).2⟩

end RSF.Sensitivity

import Artifact.Support.Probability.UniformTail.Discretize
import Artifact.Support.NoiseAnalysis.GridLaw

/-! # Sharp comparison for one projection of independent uniform residues

A strict distribution function keeps the complementary tail inclusive
even for atomic inputs. Every sum uses the actual law, so no extra
independence between different rows is needed.
-/

noncomputable section
namespace RSFBase.NoiseAnalysis
open UniformTail MeasureTheory ProbabilityTheory Set Matrix Real

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} {X : I → Ω → ℝ} {Y T : Ω → ℝ}

private def below (μ : Measure Ω) (Y : Ω → ℝ) (t : ℝ) :=
  μ.real {ω | Y ω < t}

private theorem add_cdf (hY : AEMeasurable Y μ) (hT : AEMeasurable T μ)
    (hind : IndepFun Y T μ) (t : ℝ) :
    below μ (Y+T) t = ∫ ω, below μ T (t-Y ω) ∂μ := by
  let A := {p : ℝ × ℝ | p.2 < t-p.1}
  let g : ℝ × ℝ → ℝ := A.indicator 1
  have hm : MeasurableSet A :=
    measurableSet_lt measurable_snd (measurable_const.sub measurable_fst)
  have hg : StronglyMeasurable g := stronglyMeasurable_const.indicator hm
  have hi : Integrable g ((μ.map Y).prod (μ.map T)) := (integrable_const _).indicator hm
  have he : below μ (Y+T) t = (μ.map (fun ω => (Y ω,T ω))).real A := by
    rw [below, Measure.real_def, Measure.real_def, Measure.map_apply_of_aemeasurable
      (hY.prodMk hT) hm]
    congr 2
    ext ω
    simp [A, lt_sub_iff_add_lt']
  rw [he, hind.map_prod_eq_prod_map_map hY hT, ← integral_indicator_one hm,
    integral_prod g hi, integral_map hY hg.integral_prod_right'.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  change (∫ y, (Iio (t-Y ω)).indicator (1 : ℝ → ℝ) y ∂μ.map T) = _
  rw [integral_indicator_one measurableSet_Iio, Measure.real_def,
    Measure.map_apply_of_aemeasurable hT measurableSet_Iio]
  rfl

private def part (b : I → ℝ) (X : I → Ω → ℝ) (i : I) (ω : Ω) := 2*b i*X i ω

private theorem projection_cdf (hq : 0 < q) (hi : iIndepFun X μ)
    (hu : ∀ i, GridLaw μ q (X i)) (b : I → ℝ) (s : Finset I) :
    ∃ F, Envelope (∑ i ∈ s, b i ^ 2) F ∧
      ∀ t, F (t-(∑ i ∈ s, |b i|)/q) ≤
        2 * below μ (∑ i ∈ s, part b X i) t - 1 := by
  classical
  have hm (i) : AEMeasurable (part b X i) μ :=
    (hu i (fun x => 2*b i*x)).1.aemeasurable
  have hI : iIndepFun (part b X) μ :=
    hi.comp (fun i x => 2*b i*x) (fun i => measurable_const.mul measurable_id)
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨point, Or.inl ⟨by simp,rfl⟩,fun t => ?_⟩
    by_cases ht : 0 < t <;> simp [point, below, ht]
    norm_num
  | @insert i s his ih =>
    obtain ⟨F,hf,h⟩ := ih
    simp only [Finset.sum_insert his]
    by_cases hz : b i = 0
    · have h₀ : part b X i = 0 := funext fun ω => by simp [part,hz]
      simpa only [hz, zero_pow (by decide : (2:ℕ) ≠ 0), abs_zero, h₀, zero_add] using
        (show ∃ G, Envelope (∑ j ∈ s, b j ^ 2) G ∧
          ∀ t, G (t-(∑ j ∈ s, |b j|)/q) ≤
            2 * below μ (∑ j ∈ s, part b X j) t - 1 from ⟨F,hf,h⟩)
    refine ⟨window |b i| F, by
      rw [add_comm (b i ^ 2), ← sq_abs (b i)]
      exact hf.window (abs_pos.mpr hz), fun t => ?_⟩
    let S := ∑ j ∈ s, part b X j
    have hs : AEMeasurable S μ := s.aemeasurable_sum (fun j _ => hm j)
    have hsi : IndepFun (part b X i) S μ :=
      (hI.indepFun_finsetSum_of_notMem₀ hm his).symm
    rw [add_cdf (hm i) hs hsi, show t-(|b i| + ∑ j ∈ s, |b j|)/q =
        (t-(∑ j ∈ s, |b j|)/q)-|b i|/q by ring]
    refine (window_grid_signed hf.mono hz hq _).trans ?_
    change _ ≤ 2 * (∫ ω, below μ S (t-2*b i*X i ω) ∂μ) - 1
    rw [(hu i (fun x => below μ S (t-2*b i*x))).2, Finset.mul_sum,
      ← weight_sum hq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [show t-(∑ j ∈ s, |b j|)/q-2*b i*midpoint k =
      t-2*b i*midpoint k-(∑ j ∈ s, |b j|)/q by ring]
    refine (mul_le_mul_of_nonneg_left (h _) (by unfold uniformWeight; positivity)).trans_eq ?_
    dsimp [S]
    ring

variable [Fintype I] {b : I → ℝ} {d : ℝ}

private theorem grid_upper (hq : 0 < q) (hi : iIndepFun X μ)
    (hu : ∀ i, GridLaw μ q (X i)) (hb : 0 < ∑ i, b i ^ 2)
    (ht : 0 ≤ 2*d - (∑ i, |b i|)/q) :
    2 * μ.real {ω | d ≤ b ⬝ᵥ (fun i => X i ω)} ≤
      C * normalTail (√3 * ((2*d - (∑ i, |b i|)/q)/√(∑ i, b i^2))) := by
  obtain ⟨F,hf,h⟩ := projection_cdf hq hi hu b Finset.univ
  have hk := (hf.bound hb ht).trans (h (2*d))
  have he : {ω | d ≤ b ⬝ᵥ (fun i => X i ω)} =
      {ω | (∑ i, part b X i) ω < 2*d}ᶜ := by
    ext ω
    have e : (∑ i, part b X i) ω = 2 * (b ⬝ᵥ (fun i => X i ω)) := by
      simp [Finset.sum_apply, part, dotProduct, Finset.mul_sum, mul_assoc]
    simp only [mem_ofPred_eq,mem_compl_iff,e,not_lt]
    exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).symm
  have hm : AEMeasurable (∑ i, part b X i) μ :=
    Finset.univ.aemeasurable_sum (fun i _ => (hu i (fun x => 2*b i*x)).1.aemeasurable)
  have hn : NullMeasurableSet {ω | (∑ i, part b X i) ω < 2*d} μ :=
    hm.nullMeasurableSet_preimage measurableSet_Iio
  rw [he, probReal_compl_eq_one_sub₀ hn]
  unfold below at hk
  linarith

/-- The sharper discretization charge uses the actual sum of absolute coefficients. -/
theorem grid_abs_precise (hq : 0 < q) (hi : iIndepFun X μ)
    (hu : ∀ i, GridLaw μ q (X i)) (hb : 0 < ∑ i, b i ^ 2) (d : ℝ) :
    μ.real {ω | d ≤ |b ⬝ᵥ (fun i => X i ω)|} ≤
      C * normalTail (√3 * ((2*d - (∑ i, |b i|)/q)/√(∑ i, b i^2))) := by
  rcases le_total (2*d - (∑ i, |b i|)/q) 0 with ht | ht
  · rw [normalTail_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg ht (by positivity))), mul_one]
    exact measureReal_le_one.trans C_ge_one
  have hp := grid_upper hq hi hu hb ht
  have hn := grid_upper (b := -b) (d := d) hq hi hu (by simpa using hb) (by simpa using ht)
  simp only [Pi.neg_apply, abs_neg, neg_sq] at hn
  have e : {ω | d ≤ |b ⬝ᵥ (fun i => X i ω)|} =
      {ω | d ≤ b ⬝ᵥ (fun i => X i ω)} ∪ {ω | d ≤ (-b) ⬝ᵥ (fun i => X i ω)} := by
    ext ω
    simp [le_abs, neg_dotProduct]
  rw [e]
  refine (measureReal_union_le _ _).trans ?_
  linarith

theorem grid_threshold_le (hq : 0 < q) (hb : 0 < ∑ i, b i ^ 2) (d : ℝ) :
    √(12/(∑ i, b i^2))*d - √(3*Fintype.card I)/q ≤
      √3 * ((2*d - (∑ i, |b i|)/q)/√(∑ i, b i^2)) := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ)) (fun i => |b i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sq_abs] at he
  have hm := (Real.le_sqrt (by positivity) (by positivity)).mpr he
  rw [sqrt_mul (by positivity)] at hm
  rw [sqrt_div (by norm_num), show √12 = √3 * 2 by
      rw [show (12:ℝ) = 3*2^2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)],
    sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hs := sqrt_pos.mpr hb
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hm (sqrt_nonneg 3)]

/-- A sharp two-sided Gaussian bound, at the dimension-only threshold. -/
theorem grid_abs_gaussian (hq : 0 < q) (hi : iIndepFun X μ)
    (hu : ∀ i, GridLaw μ q (X i)) (hb : 0 < ∑ i, b i ^ 2) (d : ℝ) :
    μ.real {ω | d ≤ |b ⬝ᵥ (fun i => X i ω)|} ≤
      C * normalTail (√(12/(∑ i, b i^2))*d - √(3*Fintype.card I)/q) := by
  refine (grid_abs_precise hq hi hu hb d).trans
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans C_ge_one))
  exact measureReal_mono (fun _ h => lt_of_le_of_lt (grid_threshold_le hq hb d) h)

end RSFBase.NoiseAnalysis

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Clipped minimization of the exponential penalty

The price is allowed to vary over the whole real line. The envelope
derivative therefore covers both thresholds and all boundary prices.
-/

noncomputable section
namespace RSFBase
open Set Filter Topology

def gainInterval : Set ℝ := Icc 0.65 1.7

def gainPenalty (v : ℝ) := Real.exp (10 * (1 - v ^ 2))

def gainMarginal (v : ℝ) := 20 * v * gainPenalty v

def gainCost (p v : ℝ) := gainPenalty v + p * v

theorem hasDerivAt_gainPenalty (v : ℝ) : HasDerivAt gainPenalty (-gainMarginal v) v := by
  convert! ((((hasDerivAt_id' v).fun_pow 2).const_sub 1).const_mul 10).exp using 1
  unfold gainMarginal gainPenalty
  norm_num
  ring

theorem hasDerivAt_gainMarginal (v : ℝ) :
    HasDerivAt gainMarginal (-(20 * (20 * v ^ 2 - 1) * gainPenalty v)) v := by
  convert! ((hasDerivAt_id' v).const_mul 20).mul (hasDerivAt_gainPenalty v) using 1
  unfold gainMarginal
  ring

theorem hasDerivAt_gainCost (p v : ℝ) :
    HasDerivAt (gainCost p) (p - gainMarginal v) v := by
  convert! (hasDerivAt_gainPenalty v).add ((hasDerivAt_id' v).const_mul p) using 1
  ring

theorem gainPenalty_deriv2 (v : ℝ) :
    deriv (deriv gainPenalty) v = 20 * (20 * v ^ 2 - 1) * gainPenalty v := by
  have h : deriv gainPenalty = -gainMarginal := funext fun x => (hasDerivAt_gainPenalty x).deriv
  rw [h, (hasDerivAt_gainMarginal v).neg.deriv, neg_neg]

theorem gainPenalty_deriv2_pos {v : ℝ} (hv : v ∈ gainInterval) :
    0 < deriv (deriv gainPenalty) v := by
  rw [gainPenalty_deriv2]
  have hlo : 0.65 ≤ v := hv.1
  have h : 0 < 20 * v ^ 2 - 1 := by nlinarith [sq_nonneg (v - 0.65)]
  exact mul_pos (mul_pos (by norm_num) h) (Real.exp_pos _)

theorem gainPenalty_strictConvex : StrictConvexOn ℝ gainInterval gainPenalty := by
  refine strictConvexOn_of_deriv2_pos' (convex_Icc ..)
    (fun v _ => (hasDerivAt_gainPenalty v).continuousAt.continuousWithinAt) ?_
  exact fun _ hv => gainPenalty_deriv2_pos hv

theorem gainMarginal_pos {v : ℝ} (hv : v ∈ gainInterval) : 0 < gainMarginal v :=
  mul_pos (mul_pos (by norm_num) ((show (0 : ℝ) < 0.65 by norm_num).trans_le hv.1))
    (Real.exp_pos _)

theorem gainPenalty_strictAnti : StrictAntiOn gainPenalty gainInterval := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun v _ => (hasDerivAt_gainPenalty v).continuousAt.continuousWithinAt) ?_
  intro v hv
  rw [(hasDerivAt_gainPenalty v).deriv, neg_lt_zero]
  exact gainMarginal_pos (interior_subset hv)

theorem continuous_gainMarginal : Continuous gainMarginal :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gainMarginal x).continuousAt

theorem gainMarginal_strictAnti : StrictAntiOn gainMarginal gainInterval := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) continuous_gainMarginal.continuousOn ?_
  intro v hv
  rw [(hasDerivAt_gainMarginal v).deriv, neg_lt_zero, ← gainPenalty_deriv2]
  exact gainPenalty_deriv2_pos (interior_subset hv)

theorem gainCost_strictConvex (p : ℝ) : StrictConvexOn ℝ gainInterval (gainCost p) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc ..)
    (fun v _ => (hasDerivAt_gainCost p v).continuousAt.continuousWithinAt) ?_
  intro x hx y hy h
  rw [(hasDerivAt_gainCost p x).deriv, (hasDerivAt_gainCost p y).deriv]
  exact sub_lt_sub_left (gainMarginal_strictAnti (interior_subset hx) (interior_subset hy) h) _

/-- Constrain the price to the range of the strictly decreasing marginal. -/
def clippedGainPrice (p : ℝ) :=
  max (gainMarginal 1.7) (min (gainMarginal 0.65) p)

theorem gainMarginal_endpoints : gainMarginal 1.7 < gainMarginal 0.65 :=
  gainMarginal_strictAnti (by norm_num [gainInterval]) (by norm_num [gainInterval]) (by norm_num)

theorem exists_gainResponse (p : ℝ) :
    ∃ v ∈ gainInterval, gainMarginal v = clippedGainPrice p := by
  exact intermediate_value_Icc' (show (0.65 : ℝ) ≤ 1.7 by norm_num)
    continuous_gainMarginal.continuousOn
    (show clippedGainPrice p ∈ Icc (gainMarginal 1.7) (gainMarginal 0.65) from
      ⟨le_max_left _ _, max_le gainMarginal_endpoints.le (min_le_left _ _)⟩)

/-- Unique scalar optimizer, including either clipped endpoint. -/
def gainResponse (p : ℝ) : ℝ := (exists_gainResponse p).choose

theorem gainResponse_mem (p : ℝ) : gainResponse p ∈ gainInterval :=
  (exists_gainResponse p).choose_spec.1

theorem gainResponse_clipped (p : ℝ) : gainMarginal (gainResponse p) = clippedGainPrice p :=
  (exists_gainResponse p).choose_spec.2

theorem gainResponse_lower {p : ℝ} (hp : gainMarginal 0.65 ≤ p) :
    gainResponse p = 0.65 := by
  apply gainMarginal_strictAnti.injOn (gainResponse_mem p) (by norm_num [gainInterval])
  rw [gainResponse_clipped, clippedGainPrice, min_eq_left hp, max_eq_right gainMarginal_endpoints.le]

theorem gainResponse_upper {p : ℝ} (hp : p ≤ gainMarginal 1.7) :
    gainResponse p = 1.7 := by
  apply gainMarginal_strictAnti.injOn (gainResponse_mem p) (by norm_num [gainInterval])
  rw [gainResponse_clipped, clippedGainPrice, max_eq_left ((min_le_right _ _).trans hp)]

theorem gainResponse_unique_root {p : ℝ} (hlo : gainMarginal 1.7 ≤ p)
    (hhi : p ≤ gainMarginal 0.65) :
    gainMarginal (gainResponse p) = p ∧
    ∀ v ∈ gainInterval, gainMarginal v = p → v = gainResponse p := by
  have he : gainMarginal (gainResponse p) = p := by
    rw [gainResponse_clipped, clippedGainPrice, min_eq_right hhi, max_eq_right hlo]
  exact ⟨he, fun v hv h => gainMarginal_strictAnti.injOn hv (gainResponse_mem p) (h.trans he.symm)⟩

/-- Compactness makes the inverse marginal continuous on its closed
range. Clipping is continuous at both ends of that range. -/
theorem continuous_gainResponse : Continuous gainResponse := by
  let f : Icc (0.65 : ℝ) 1.7 → ℝ := fun v => gainMarginal v.val
  have hf : Continuous f := continuous_gainMarginal.comp continuous_subtype_val
  have hi : Function.Injective f := fun x y he =>
    Subtype.ext (gainMarginal_strictAnti.injOn x.property y.property he)
  let g : ℝ → Icc (0.65 : ℝ) 1.7 := fun p => ⟨gainResponse p, gainResponse_mem p⟩
  have hg : Continuous g := by
    rw [(hf.isClosedEmbedding hi).isEmbedding.continuous_iff]
    have he : f ∘ g = clippedGainPrice := funext gainResponse_clipped
    rw [he]
    exact continuous_const.max (continuous_const.min continuous_id)
  exact continuous_subtype_val.comp hg

/-- Strict optimality for the coordinate objective, including the two
cases where an unconstrained zero lies outside the allowed interval. -/
theorem gainResponse_strict_min (p : ℝ) {v : ℝ} (hv : v ∈ gainInterval)
    (hne : v ≠ gainResponse p) : gainCost p (gainResponse p) < gainCost p v := by
  have hu := gainResponse_mem p
  have hd := hasDerivAt_gainCost p (gainResponse p)
  rcases lt_or_gt_of_ne hne with h | h
  · have hq : p ≤ gainMarginal (gainResponse p) := by
      by_cases hp : gainMarginal 0.65 ≤ p
      · rw [gainResponse_lower hp] at h
        exact (h.not_ge hv.1).elim
      rw [gainResponse_clipped, clippedGainPrice, min_eq_right (le_of_not_ge hp)]
      exact le_max_right _ _
    have hs := ((gainCost_strictConvex p).slope_lt_of_hasDerivAt hv hu h hd).trans_le
      (sub_nonpos.mpr hq)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h), zero_mul] at hs
    exact sub_neg.mp hs
  · have hq : gainMarginal (gainResponse p) ≤ p := by
      by_cases hp : p ≤ gainMarginal 1.7
      · rw [gainResponse_upper hp] at h
        exact (h.not_ge hv.2).elim
      rw [gainResponse_clipped, clippedGainPrice]
      exact max_le (le_of_not_ge hp) (min_le_right _ _)
    have hs := (sub_nonneg.mpr hq).trans_lt
      ((gainCost_strictConvex p).lt_slope_of_hasDerivAt hu hv h hd)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h), zero_mul] at hs
    exact sub_pos.mp hs

def gainValue (p : ℝ) := gainCost p (gainResponse p)

theorem gainValue_le (p : ℝ) {v : ℝ} (hv : v ∈ gainInterval) :
    gainValue p ≤ gainCost p v := by
  rcases eq_or_ne v (gainResponse p) with rfl | hne
  · exact le_rfl
  exact (gainResponse_strict_min p hv hne).le

theorem gainValue_isLeast (p : ℝ) : IsLeast (gainCost p '' gainInterval) (gainValue p) := by
  refine ⟨⟨_, gainResponse_mem p, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact gainValue_le p hv

theorem gainValue_difference (p q : ℝ) :
    gainResponse q * (q - p) ≤ gainValue q - gainValue p ∧
    gainValue q - gainValue p ≤ gainResponse p * (q - p) := by
  have hp := gainValue_le p (gainResponse_mem q)
  have hq := gainValue_le q (gainResponse_mem p)
  unfold gainValue gainCost at hp hq ⊢
  constructor <;> linarith only [hp, hq]

theorem gainValue_slope {p q : ℝ} (hne : q ≠ p) :
    min (gainResponse p) (gainResponse q) ≤ slope gainValue p q ∧
    slope gainValue p q ≤ max (gainResponse p) (gainResponse q) := by
  obtain ⟨h₁, h₂⟩ := gainValue_difference p q
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr h₂),
      ((div_le_iff_of_neg (sub_neg.mpr h)).mpr h₁).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr h₁),
      ((div_le_iff₀ (sub_pos.mpr h)).mpr h₂).trans (le_max_left _ _)⟩

/-- The value function is differentiable even at a clipping threshold.
The proof bounds the secant between the two continuous optimizer values. -/
theorem hasDerivAt_gainValue (p : ℝ) : HasDerivAt gainValue (gainResponse p) p := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Tendsto gainResponse (𝓝[≠] p) (𝓝 (gainResponse p)) :=
    continuous_gainResponse.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ => gainResponse p) (𝓝[≠] p) (𝓝 (gainResponse p)) :=
    tendsto_const_nhds
  have hl := hc.min h
  have hu := hc.max h
  rw [min_self] at hl
  rw [max_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (gainValue_slope (show q ≠ p from hq)).1
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (gainValue_slope (show q ≠ p from hq)).2

end RSFBase

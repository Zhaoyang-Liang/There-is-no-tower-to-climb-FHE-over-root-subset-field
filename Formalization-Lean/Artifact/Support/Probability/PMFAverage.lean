import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform

/-! # Averaging bounds over discrete conditioning data

Only histories of positive probability need a conditional estimate.
The underlying type need not be finite or countable. Every PMF is
concentrated on its countable support and assigns mass to all subsets.
-/

noncomputable section
namespace RSFBase.DiscreteLaw
open MeasureTheory Set
open scoped ENNReal

variable {Ω H : Type*}

def prob (p : PMF Ω) (A : Set Ω) := (p.toOuterMeasure A).toReal

theorem prob_nonneg (p : PMF Ω) (A : Set Ω) : 0 ≤ prob p A := ENNReal.toReal_nonneg

theorem prob_mono (p : PMF Ω) {A B : Set Ω} (h : A ∩ p.support ⊆ B) :
    prob p A ≤ prob p B :=
  ENNReal.toReal_mono (by rw [PMF.toOuterMeasure_apply]; exact p.tsum_coe_indicator_ne_top _)
    (p.toOuterMeasure_mono h)

theorem prob_le_one (p : PMF Ω) (A : Set Ω) : prob p A ≤ 1 := by
  refine (prob_mono p (show A ∩ p.support ⊆ univ from subset_univ _)).trans_eq ?_
  rw [prob, (p.toOuterMeasure_apply_eq_one_iff _).mpr (subset_univ _), ENNReal.toReal_one]

theorem prob_map (p : PMF Ω) (f : Ω → H) (A : Set H) :
    prob (p.map f) A = prob p (f ⁻¹' A) := by rw [prob, PMF.toOuterMeasure_map_apply]; rfl

theorem prob_eq_real [MeasurableSpace Ω] (p : PMF Ω) {A : Set Ω} (h : MeasurableSet A) :
    prob p A = p.toMeasure.real A := by
  rw [Measure.real_def, p.toMeasure_apply_eq_toOuterMeasure_apply h, prob]

def avg (p : PMF Ω) (g : Ω → ℝ) := ∑' ω, (p ω).toReal * g ω

theorem avg_indicator (p : PMF Ω) (A : Set Ω) :
    avg p (A.indicator (1 : Ω → ℝ)) = prob p A := by
  classical
  rw [avg, prob, PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq
    (fun ω => by by_cases h : ω ∈ A <;> simp [h, p.apply_ne_top])]
  exact tsum_congr fun ω => by by_cases h : ω ∈ A <;> simp [h]

private theorem bounded_summable (p : PMF Ω) {g : Ω → ℝ} (hg : ∀ ω, g ω ∈ Icc (0:ℝ) 1) :
    Summable fun ω => (p ω).toReal * g ω :=
  (ENNReal.summable_toReal p.tsum_coe_ne_top).of_nonneg_of_le
    (fun ω => mul_nonneg ENNReal.toReal_nonneg (hg ω).1)
    (fun ω => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg ω).2)

theorem avg_add_le (p : PMF Ω) {g δ : Ω → ℝ} {C : ℝ}
    (hg : ∀ ω, g ω ∈ Icc (0:ℝ) 1) (hd : ∀ ω, δ ω ∈ Icc (0:ℝ) 1)
    (h : ∀ ω ∈ p.support, g ω ≤ C + δ ω) :
    avg p g ≤ C + avg p δ := by
  have hs := (ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right C
  have he : (∑' ω, (p ω).toReal * C) = C := by
    rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe,
      ENNReal.toReal_one, one_mul]
  unfold avg
  conv => rhs; lhs; rw [← he]
  rw [← hs.tsum_add (bounded_summable p hd)]
  refine (bounded_summable p hg).tsum_le_tsum (fun ω => ?_) (hs.add (bounded_summable p hd))
  by_cases hω : ω ∈ p.support
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h ω hω) ENNReal.toReal_nonneg
  · simp [(p.apply_eq_zero_iff ω).mpr hω]

def given (p : PMF Ω) (Y : Ω → H) (x : H) : PMF Ω := by
  classical
  exact if h : ∃ ω ∈ {ω | Y ω = x}, ω ∈ p.support then p.filter _ h else p

theorem given_eq (p : PMF Ω) (Y : Ω → H) {x : H}
    (h : ∃ ω ∈ {ω | Y ω = x}, ω ∈ p.support) :
    given p Y x = p.filter _ h := by simp only [given,h,↓reduceDIte]

theorem given_support (p : PMF Ω) (Y : Ω → H) {x : H} (hx : x ∈ (p.map Y).support) :
    (given p Y x).support = {ω | Y ω = x} ∩ p.support := by
  obtain ⟨ω,hω,he⟩ := (PMF.mem_support_map_iff Y p x).mp hx
  rw [given_eq p Y ⟨ω,he,hω⟩, PMF.support_filter]

/-- Read one conditional mass directly from the joint law. -/
theorem given_map_apply {R : Type*} (p : PMF Ω) (Z : Ω → H) (U : Ω → R)
    {z : H} (hz : z ∈ (p.map Z).support) (u : R) :
    (given p Z z).map U u =
      p.map (fun ω => (Z ω,U ω)) (z,u) * ((p.map Z) z)⁻¹ := by
  classical
  obtain ⟨ω,hω,he⟩ := (PMF.mem_support_map_iff Z p z).mp hz
  have hf : (∑' w, {w | Z w = z}.indicator p w) = (p.map Z) z := by
    rw [← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [given_eq p Z ⟨ω,he,hω⟩, PMF.map_apply, PMF.map_apply (fun ω => (Z ω,U ω)),
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun w => ?_
  rw [PMF.filter_apply, hf]
  by_cases hw : Z w = z <;> by_cases hu : u = U w <;> simp [hw,hu,Ne.symm]

theorem given_uniform_of_flat {R : Type*} [Fintype R] [Nonempty R]
    (p : PMF Ω) (Z : Ω → H) (U : Ω → R) {z : H} (hz : z ∈ (p.map Z).support)
    (he : ∀ u v, p.map (fun ω => (Z ω,U ω)) (z,u) = p.map (fun ω => (Z ω,U ω)) (z,v)) :
    (given p Z z).map U = PMF.uniformOfFintype _ := by
  let r := (given p Z z).map U
  apply PMF.ext
  intro u
  have h (v : R) : r v = r u := by
    unfold r
    rw [given_map_apply p Z U hz v, given_map_apply p Z U hz u, he v u]
  have hc : (Fintype.card R : ℝ≥0∞) * r u = 1 := by
    have ht := r.tsum_coe
    rw [tsum_fintype, Finset.sum_congr rfl (fun v _ => h v), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at ht
    exact ht
  rw [PMF.uniformOfFintype_apply]
  have hn : (Fintype.card R : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change r u = _
  calc
    r u = (Fintype.card R : ℝ≥0∞)⁻¹ * ((Fintype.card R : ℝ≥0∞) * r u) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn (by finiteness), one_mul]
    _ = _ := by rw [hc, mul_one]

theorem bind_given (p : PMF Ω) (Y : Ω → H) : (p.map Y).bind (given p Y) = p := by
  classical
  apply PMF.ext
  intro ω
  rw [PMF.bind_apply, tsum_eq_single (Y ω)]
  · by_cases h : ω ∈ p.support
    · have hx := (PMF.mem_support_map_iff Y p (Y ω)).mpr ⟨ω,h,rfl⟩
      have he : (∑' w, {w | Y w = Y ω}.indicator p w) = (p.map Y) (Y ω) := by
        rw [← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply_singleton,
          PMF.toOuterMeasure_map_apply]
        rfl
      rw [given_eq p Y ⟨ω,rfl,h⟩, PMF.filter_apply, he, indicator_of_mem (by rfl),
        mul_left_comm, ENNReal.mul_inv_cancel ((PMF.mem_support_iff _ _).mp hx)
          (PMF.apply_ne_top _ _), mul_one]
    · rw [(p.apply_eq_zero_iff ω).mpr h]
      by_cases hx : Y ω ∈ (p.map Y).support
      · rw [(PMF.apply_eq_zero_iff _ ω).mpr (by rw [given_support p Y hx]; simp [h]), mul_zero]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, zero_mul]
  · intro x hx
    by_cases h : x ∈ (p.map Y).support
    · rw [(PMF.apply_eq_zero_iff _ ω).mpr (by rw [given_support p Y h]; simp [Ne.symm hx]),
        mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr h, zero_mul]

theorem prob_given (p : PMF Ω) (Y : Ω → H) (A : Set Ω) :
    prob p A = avg (p.map Y) (fun x => prob (given p Y x) A) := by
  conv => lhs; rw [← bind_given p Y, prob, PMF.toOuterMeasure_bind_apply]
  rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (by rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_coe_indicator_ne_top _ _))]
  simp only [avg, prob, ENNReal.toReal_mul]

theorem average_bound (p : PMF Ω) (Y : Ω → H) (A : Set Ω) {C : ℝ} {δ : H → ℝ}
    (hd : ∀ x, δ x ∈ Icc (0:ℝ) 1)
    (h : ∀ x ∈ (p.map Y).support, prob (given p Y x) A ≤ C + δ x) :
    prob p A ≤ C + avg (p.map Y) δ := by
  rw [prob_given p Y]
  exact avg_add_le _ (fun _ => ⟨prob_nonneg _ _, prob_le_one _ _⟩) hd h

end RSFBase.DiscreteLaw

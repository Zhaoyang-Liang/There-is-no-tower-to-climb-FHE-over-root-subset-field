import Artifact.Support.Probability.UniformTail.Comparison

/-! # Starting the comparison at a point mass

The strict distribution function of zero, rescaled to [-1,1], starts the
recursion. Its first uniform average gives the continuous uniform law.
-/

noncomputable section
namespace RSFBase.UniformTail
open Real MeasureTheory Set

variable {f F : ℝ → ℝ} {a V x : ℝ}

def box (a : ℝ) : ℝ → ℝ := (Icc (-a) a).indicator (fun _ => 1/a)

theorem box_eq (hx : x ∈ Icc (-a) a) : box a x = 1/a :=
  indicator_of_mem hx _

theorem box_zero (hx : x ∉ Icc (-a) a) : box a x = 0 :=
  indicator_of_notMem hx _

private theorem box_shape (ha : 0 < a) : Shape (box a) := by
  have hn (x) : 0 ≤ box a x := by
    by_cases h : x ∈ Icc (-a) a
    · rw [box_eq h]; positivity
    · rw [box_zero h]
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [box, indicator, mem_Icc, ← abs_le, abs_neg]
  · intro x y d h hd
    by_cases hx : x ∈ Icc (-a) a
    · by_cases hy : y+d ∈ Icc (-a) a
      · rw [box_eq hx, box_eq hy,
          box_eq (show x+d ∈ Icc (-a) a by constructor <;> linarith [hx.1,hy.2]),
          box_eq (show y ∈ Icc (-a) a by constructor <;> linarith [hx.1,hy.2])]
      rw [box_zero hy, mul_zero]
      exact mul_nonneg (hn _) (hn _)
    rw [box_zero hx, zero_mul]
    exact mul_nonneg (hn _) (hn _)
  · intro z hz hp
    by_cases h : z ∈ Icc (-a) a
    · exact continuousOn_const.congr (fun y hy => box_eq
        ⟨(neg_nonpos.mpr ha.le).trans hy.1, hy.2.trans h.2⟩)
    rw [box_zero h] at hp
    exact (lt_irrefl _ hp).elim
  · intro r s
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Icc

private theorem box_mass (ha : 0 < a) (hx : 0 ≤ x) (hx' : x ≤ a) :
    mass (box a) x = x/a := by
  have h : (∫ u in (0:ℝ)..x, box a u) = ∫ _ in (0:ℝ)..x, 1/a :=
    intervalIntegral.integral_congr_Ioo_of_le hx (fun y hy =>
      box_eq ⟨(neg_nonpos.mpr ha.le).trans hy.1.le, hy.2.le.trans hx'⟩)
  rw [mass, h, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem box_profile (ha : 0 < a) : Profile (box a) a (a^2) := by
  refine ⟨box_shape ha, measurable_const.indicator measurableSet_Icc, ha,
    fun x hx => box_zero (fun h => hx.not_ge (abs_le.mpr h)),
    (box_mass ha ha.le le_rfl).trans (div_self ha.ne'), ?_⟩
  have h : (∫ u in (0:ℝ)..a, u^2 * box a u) = ∫ u in (0:ℝ)..a, u^2 * (1/a) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ha.le
    exact fun u hu => congrArg _ (box_eq ⟨(neg_nonpos.mpr ha.le).trans hu.1.le,hu.2.le⟩)
  rw [second, h, intervalIntegral.integral_mul_const, integral_pow]
  norm_num
  field_simp

theorem box_compared (ha : 0 < a) : Compared (box a) a (a^2) := by
  have hf := box_profile ha
  refine ⟨hf, by positivity, fun t ht => ?_⟩
  rcases le_total t a with h | h
  · exact hf.small (by positivity) ht (by rwa [sqrt_sq ha.le])
  rw [hf.full h, cap_eq (by positivity)]
  exact sub_le_self _ (mul_nonneg (le_trans zero_le_one C_ge_one) (normalTail_nonneg _))

def point (t : ℝ) : ℝ := if 0 < t then 1 else -1

theorem point_mono : Monotone point := by
  intro x y h
  unfold point
  split_ifs <;> linarith

private theorem point_mass (t : ℝ) : mass point t = |t| := by
  rcases le_total 0 t with h | h
  · have he : (∫ u in (0:ℝ)..t, point u) = ∫ _ in (0:ℝ)..t, (1:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le h (fun u hu => by simp [point, hu.1])
    rw [mass, he, intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg h]
    ring
  · have he : (∫ u in t..0, point u) = ∫ _ in t..0, (-1:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le h (fun u hu => by simp [point, hu.2.not_gt])
    rw [mass, intervalIntegral.integral_symm, he, intervalIntegral.integral_const,
      smul_eq_mul, abs_of_nonpos h]
    ring

theorem point_window (ha : 0 < a) : window a point = mass (box a) := by
  have h (t : ℝ) : window a point t = (|t+a|-|t-a|)/(2*a) := by
    rw [window, ← mass_sub (fun _ _ => point_mono.intervalIntegrable), point_mass, point_mass]
  have e (t : ℝ) (ht : 0 ≤ t) : window a point t = mass (box a) t := by
    rw [h, abs_of_nonneg (by linarith : 0 ≤ t+a)]
    rcases le_total t a with ht' | ht'
    · rw [abs_of_nonpos (sub_nonpos.mpr ht'), box_mass ha ht ht']
      field_simp
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr ht'), (box_profile ha).full ht',
        div_eq_iff (by positivity)]
      ring
  ext t
  rcases le_total 0 t with ht | ht
  · exact e t ht
  have he := e (-t) (by linarith)
  rw [(box_shape ha).mass_neg, h, show -t+a = -(t-a) by ring,
    show -t-a = -(t+a) by ring, abs_neg, abs_neg, ← neg_sub, neg_div] at he
  rw [h]
  exact neg_injective he

/-- Each added uniform term contributes the square of its half-width to V. -/
def Envelope (V : ℝ) (F : ℝ → ℝ) : Prop :=
  (V = 0 ∧ F = point) ∨ ∃ b f, Compared f b V ∧ F = mass f

theorem Envelope.mono (hf : Envelope V F) : Monotone F := by
  rcases hf with ⟨_,rfl⟩ | ⟨_,f,hf,rfl⟩
  · exact point_mono
  intro x y h
  apply sub_nonneg.mp
  rw [mass_sub hf.int]
  exact intervalIntegral.integral_nonneg h (fun u _ => hf.nn u)

theorem Envelope.window (hf : Envelope V F) (ha : 0 < a) :
    Envelope (V+a^2) (UniformTail.window a F) := by
  right
  rcases hf with ⟨rfl,rfl⟩ | ⟨b,f,hf,rfl⟩
  · rw [zero_add]
    exact ⟨a, box a, box_compared ha, point_window ha⟩
  refine ⟨b+a,UniformTail.window a f,hf.window ha,funext fun t => ?_⟩
  rw [hf.window_mass, UniformTail.window, intervalIntegral.integral_comp_add_left (mass f),
    sub_eq_add_neg]

theorem Envelope.bound (hf : Envelope V F) (hv : 0 < V) (hx : 0 ≤ x) :
    1 - C * normalTail (√3 * (x/√V)) ≤ F x := by
  rcases hf with ⟨h,_⟩ | ⟨b,f,hf,rfl⟩
  · exact (hv.ne' h).elim
  rw [← cap_eq (by positivity)]
  exact hf.bound _ hx

end RSFBase.UniformTail

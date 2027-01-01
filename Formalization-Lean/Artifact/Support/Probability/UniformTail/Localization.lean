import Artifact.Support.Probability.UniformTail.Matching

/-! # A one-dimensional moment comparison with a truncated exponential

This proves the localization step directly by moving mass across the
matching point, using no general localization theorem.
-/

noncomputable section
namespace RSFBase.UniformTail
open MeasureTheory Set Real

variable {f g : ℝ → ℝ} {t a b d : ℝ}

theorem mass_sub (hi : ∀ u v, IntervalIntegrable f volume u v) (a b : ℝ) :
    mass f b - mass f a = ∫ x in a..b, f x :=
  intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)

private theorem weighted_sub (hi : ∀ u v, IntervalIntegrable f volume u v)
    (a b d : ℝ) :
    (∫ x in a..b, (x^2-d^2) * f x) =
      second f b - second f a - d^2 * (mass f b - mass f a) := by
  have hw (x y) : IntervalIntegrable (fun u => u^2 * f u) volume x y :=
    (hi _ _).continuousOn_mul (by fun_prop)
  simp only [sub_mul, second]
  rw [intervalIntegral.integral_sub (hw _ _) ((hi _ _).const_mul _),
    intervalIntegral.integral_const_mul, mass_sub hi,
    intervalIntegral.integral_interval_sub_left (hw _ _) (hw _ _)]

theorem compare_tail (hi : ∀ u v, IntervalIntegrable f volume u v)
    (hg : ∀ u v, IntervalIntegrable g volume u v) (hn : ∀ u, 0 ≤ f u)
    (ht : 0 ≤ t) (hd : d ∈ Icc t b)
    (he : mass f t = mass g t) (hd' : mass g d = mass f b)
    (hl : second g t ≤ second f t) (hu : ∀ u, t ≤ u → f u ≤ g u) :
    second g d ≤ second f b := by
  have ha := intervalIntegral.integral_mono_on hd.1
    ((hg _ _).continuousOn_mul (by fun_prop : ContinuousOn (fun x : ℝ => x^2-d^2) _))
    ((hi _ _).continuousOn_mul (by fun_prop : ContinuousOn (fun x : ℝ => x^2-d^2) _))
    (fun x hx => mul_le_mul_of_nonpos_left (hu x hx.1) (by nlinarith [hx.1,hx.2]))
  have hb : 0 ≤ ∫ x in d..b, (x^2-d^2) * f x :=
    intervalIntegral.integral_nonneg hd.2 fun x hx =>
      mul_nonneg (by nlinarith [hx.1,hd.1]) (hn _)
  rw [weighted_sub hg, weighted_sub hi, hd', he] at ha
  rw [weighted_sub hi] at hb
  linarith

/-- The comparison density has matching mass at the prescribed node
and total mass one. The new endpoint d may be smaller than b. -/
theorem Shape.localize (hf : Shape f) (ht : 0 < t) (hb : 0 < b) (hm : mass f b = 1)
    (hsmall : mass f t < 1) :
    ∃ a d : ℝ, 0 ≤ a ∧ t ≤ d ∧ 0 < f t ∧ mass (model f t a) d = 1 ∧
      mass f t = mass (model f t a) t ∧ second (model f t a) d ≤ second f b := by
  have htb : t < b := by
    by_contra! h
    exact hsmall.not_ge (hm ▸ hf.mass_mono hb.le h)
  have hp : 0 < f t := by
    by_contra! h
    have he : mass f b - mass f t = 0 := by
      rw [mass_sub hf.int]
      refine (intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0:ℝ)) htb.le ?_).trans
        (by simp)
      intro x hx
      exact le_antisymm ((hf.anti ht.le hx.1.le).trans h) (hf.nn _)
    linarith
  obtain ⟨a,ha,he⟩ := hf.match_rate ht hp
  obtain ⟨d,hd,hd'⟩ := hf.match_cut ht hp he htb.le
  exact ⟨a,d,ha,hd.1,hp,hd'.trans hm,he,
    compare_tail hf.int (fun _ _ => (model_cont f t a).intervalIntegrable _ _)
      hf.nn ht.le hd he hd' (hf.compare_left ht hp he) (fun _ hu => hf.model_right ht hp he hu)⟩

end RSFBase.UniformTail

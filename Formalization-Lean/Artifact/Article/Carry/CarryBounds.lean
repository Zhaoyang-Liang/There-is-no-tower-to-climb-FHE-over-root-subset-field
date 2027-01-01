import Artifact.Support.NoiseAnalysis.GridLaw

/-! # Integral threshold and the exponential bound (n:prop:carry)

The input vector alone defines the row tests. The validity event and
the other component may depend arbitrarily on that vector.
-/

noncomputable section
namespace RSF.Carry
open RSFBase RSFBase.NoiseAnalysis MeasureTheory ProbabilityTheory Matrix Real

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] {b : J → I → ℝ} {X : Ω → I → ℝ}
    {V : Set Ω} {H : Ω → J → ℤ} {c z d : ℝ}

def energy (u : I → ℝ) := ∑ i, u i ^ 2

theorem energy_nonneg (u : I → ℝ) : 0 ≤ energy u := by unfold energy; positivity

def threshold (z c : ℝ) : ℝ := (⌊z⌋ : ℝ) + 1 - c

theorem threshold_gt (z c : ℝ) : z-c < threshold z c :=
  by unfold threshold; linarith [Int.lt_floor_add_one z]

def large (H : Ω → J → ℤ) (z : ℝ) : Set Ω := {ω | ∃ j, z < |(H ω j : ℝ)|}

def residualBound (V : Set Ω) (H : Ω → J → ℤ) (b : J → I → ℝ) (X : Ω → I → ℝ)
    (c : ℝ) : Prop := ∀ ω ∈ V, ∀ j, |(H ω j:ℝ) - b j ⬝ᵥ X ω| ≤ c

def crosses (b : J → I → ℝ) (d : ℝ) : Set (I → ℝ) := {x | ∃ j, d ≤ |b j ⬝ᵥ x|}

omit [MeasurableSpace Ω] in
theorem large_subset (hr : residualBound V H b X c) (z : ℝ) :
    V ∩ large H z ⊆ X ⁻¹' crosses b (threshold z c) := by
  rintro ω ⟨hV, j, hj⟩
  refine ⟨j, ?_⟩
  have hs : (⌊z⌋:ℝ) + 1 ≤ |(H ω j:ℝ)| := by
    rw [← Int.cast_abs] at hj ⊢
    exact_mod_cast Int.add_one_le_of_lt (Int.floor_lt.mpr hj)
  have ht := abs_add_le ((H ω j:ℝ) - b j ⬝ᵥ X ω) (b j ⬝ᵥ X ω)
  rw [sub_add_cancel] at ht
  unfold threshold
  linarith [hr ω hV j]

/-- Nonzero rows only. The remaining rows cannot cross a positive threshold. -/
theorem crosses_le [IsFiniteMeasure μ] [Fintype J] (hd : 0 < d)
    (B : J → ℝ) (h : ∀ j, 0 < energy (b j) →
      μ.real {ω | d ≤ |b j ⬝ᵥ X ω|} ≤ B j) :
    μ.real (X ⁻¹' crosses b d) ≤ ∑ j with 0 < energy (b j), B j := by
  let D := Finset.univ.filter (fun j => 0 < energy (b j))
  let f := fun j => {ω | d ≤ |b j ⬝ᵥ X ω|}
  refine (measureReal_mono (μ := μ) (s₂ := ⋃ j ∈ D, f j) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le D f).trans
      (Finset.sum_le_sum fun j hj => h j (Finset.mem_filter.mp hj).2))
  rintro ω ⟨j, hj⟩
  refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
  by_contra! hn
  have he : ∀ i, b j i = 0 := by
    intro i
    have h₀ : b j i ^ 2 ≤ energy (b j) :=
      Finset.single_le_sum (f := fun i => b j i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  simp [dotProduct, he] at hj
  exact hd.not_ge hj

def expBound [Fintype J] (b : J → I → ℝ) (d : ℝ) : ℝ :=
  2 * ∑ j with 0 < energy (b j), exp (-6*d^2 / energy (b j))

variable {q : ℕ} {Y : I → Ω → ℝ}

theorem grid_exponential [IsFiniteMeasure μ] [Fintype J] (hq : 0 < q)
    (hi : iIndepFun Y μ) (hu : ∀ i, GridLaw μ q (Y i)) (b : J → I → ℝ) (hd : 0 < d) :
    μ.real ((fun ω i => Y i ω) ⁻¹' crosses b d) ≤ expBound b d := by
  rw [expBound, Finset.mul_sum]
  refine crosses_le hd _ fun j hj => ?_
  have hm := grid_isotropic hq hi hu (gridVariance_le q) (b j)
  have hv : 0 < 1/12 * energy (b j) := by positivity
  refine (subgaussian_abs_ge hm hv.le hd).trans_eq ?_
  change gaussianTail 2 (1/12 * energy (b j)) d = _
  rw [gaussianTail, ite_eq_right hv.ne']
  congr 2
  field_simp
  ring

theorem exponential [IsFiniteMeasure μ] [Fintype J] (hq : 0 < q)
    (hi : iIndepFun Y μ) (hu : ∀ i, GridLaw μ q (Y i))
    (hr : residualBound V H b (fun ω i => Y i ω) c) (hd : 0 < threshold z c) :
    μ.real (V ∩ large H z) ≤ expBound b (threshold z c) :=
  (measureReal_mono (large_subset hr z)).trans (grid_exponential hq hi hu b hd)

theorem expBound_relax [Fintype J] (b : J → I → ℝ) (hz : c < z) :
    expBound b (threshold z c) ≤ expBound b (z-c) := by
  have hd := threshold_gt z c
  unfold expBound
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by norm_num)
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (by nlinarith) (energy_nonneg _)

theorem expBound_budget [Fintype J] {A h δ : ℝ}
    (ha : 0 ≤ A) (hh : 0 ≤ h) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hb : ∀ j, energy (b j) ≤ A^2*h)
    (hz : c + A * √(h * log (2*Fintype.card J/δ) / 6) ≤ z) :
    expBound b (threshold z c) ≤ δ := by
  rcases isEmpty_or_nonempty J with he | he
  · simpa [expBound] using hδ.le
  let n : ℝ := Fintype.card J
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  have hp : 0 < n := by linarith
  have hL : 0 ≤ log (2*n/δ) := log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hm : A * √(h * log (2*n/δ) / 6) ≤ threshold z c :=
    (show A * √(h * log (2*n/δ) / 6) ≤ z-c by unfold n; linarith).trans (threshold_gt z c).le
  have hs := pow_le_pow_left₀ (by positivity) hm 2
  rw [mul_pow, sq_sqrt (by positivity)] at hs
  rw [expBound, Finset.mul_sum]
  calc
    _ ≤ ∑ _j : J, δ/n := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun j => 0 < energy (b j)) (f := fun _ => δ/n)]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j hj => ?_) (by positivity)
      have he := (Finset.mem_filter.mp hj).2
      have hl := mul_le_mul_of_nonneg_left (hb j) hL
      calc
        _ ≤ 2 * exp (-log (2*n/δ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [exp_le_exp, div_le_iff₀ he]
          linarith
        _ = _ := by rw [exp_neg, exp_log (by positivity), inv_div]; ring
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hp.ne'

end RSF.Carry

import Artifact.Support.NoiseAnalysis.TailBounds
import Mathlib.Tactic.Linarith

/-! # First failures with one shared event

Checkpoints are numbered from zero. No independence is assumed.
-/

namespace RSFBase.NoiseAnalysis
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def passed (K : Set Ω) (F : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  {ω | ω ∈ K ∧ ∀ i < n, ω ∉ F i}

omit [MeasurableSpace Ω] in
theorem passed_succ (K : Set Ω) (F : ℕ → Set Ω) (n : ℕ) :
    passed K F (n+1) = passed K F n \ F n := by
  ext ω
  exact ⟨fun h => ⟨⟨h.1, fun i hi => h.2 i (by omega)⟩, h.2 n (by omega)⟩,
    fun h => ⟨h.1.1, fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h.1.2 i hi
      · exact h.2⟩⟩

theorem first_failure (K : Set Ω) (F : ℕ → Set Ω) (n : ℕ)
    {δ : ℝ} (hK : μ.real Kᶜ ≤ δ) :
    μ.real {ω | ∃ i < n, ω ∈ F i} ≤ δ +
      ∑ i ∈ Finset.range n, μ.real (passed K F i ∩ F i) := by
  classical
  refine (many_outputs μ (G := K) (Finset.range n) _ (fun i => passed K F i ∩ F i) ?_).trans
    (add_le_add hK le_rfl)
  intro ω hk hw
  change ∃ i < n, ω ∈ F i at hw
  obtain ⟨hi, hf⟩ := Nat.find_spec hw
  refine ⟨Nat.find hw, Finset.mem_range.mpr hi, ⟨hk, ?_⟩, hf⟩
  intro j hj h
  exact Nat.find_min hw hj ⟨lt_trans hj hi, h⟩

theorem first_failure_marginal (K : Set Ω) (F : ℕ → Set Ω) (n : ℕ) :
    ∑ i ∈ Finset.range n, μ.real (passed K F i ∩ F i) ≤
      ∑ i ∈ Finset.range n, μ.real (K ∩ F i) :=
  Finset.sum_le_sum fun _ _ => measureReal_mono (fun _ h => ⟨h.1.1, h.2⟩)

/-- The product bound needs the probability of failing the current test
given the entire successful prefix. Null prefixes need no conditional law. -/
theorem first_failure_product (K : Set Ω) (F : ℕ → Set Ω) (n : ℕ)
    (hm : MeasurableSet K) (hf : ∀ i < n, MeasurableSet (F i))
    {δ : ℝ} (hK : μ.real Kᶜ ≤ δ) (q : ℕ → ℝ) (hq : ∀ i < n, q i ≤ 1)
    (h : ∀ i < n, 0 < μ.real (passed K F i) →
      μ.real (passed K F i ∩ F i) / μ.real (passed K F i) ≤ q i) :
    μ.real {ω | ∃ i < n, ω ∈ F i} ≤ 1 - (1 - δ) * ∏ i ∈ Finset.range n, (1 - q i) := by
  have hbase : passed K F 0 = K := by ext; simp [passed]
  have hrec (r : ℕ) (hr : r ≤ n) :
      MeasurableSet (passed K F r) ∧
      (1 - δ) * ∏ i ∈ Finset.range r, (1 - q i) ≤ μ.real (passed K F r) := by
    induction r with
    | zero =>
      rw [hbase, Finset.range_zero, Finset.prod_empty, mul_one]
      rw [probReal_compl_eq_one_sub hm] at hK
      exact ⟨hm, by linarith⟩
    | succ r ih =>
      obtain ⟨hm', hi⟩ := ih (by omega)
      have hlt : r < n := hr
      rw [passed_succ, Finset.prod_range_succ, ← mul_assoc]
      refine ⟨hm'.diff (hf r hlt), (mul_le_mul_of_nonneg_right hi
        (sub_nonneg.mpr (hq r hlt))).trans ?_⟩
      rcases measureReal_nonneg (μ := μ) (s := passed K F r) |>.eq_or_lt with hz | hp
      · rw [← hz, zero_mul]; exact measureReal_nonneg
      have hb := (div_le_iff₀ hp).mp (h r hlt hp)
      have ht := measureReal_inter_add_sdiff (μ := μ) (s := passed K F r) (hf r hlt)
      linarith
  obtain ⟨ha, hb⟩ := hrec n le_rfl
  refine (measureReal_mono (s₂ := (passed K F n)ᶜ) ?_ (measure_ne_top μ _)).trans ?_
  · rintro ω ⟨i, hi, hw⟩ hn
    exact hn.2 i hi hw
  · rw [probReal_compl_eq_one_sub ha]
    exact sub_le_sub_left hb _

end RSFBase.NoiseAnalysis

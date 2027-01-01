import Artifact.Support.NoiseAnalysis.Deterministic
import Mathlib.MeasureTheory.Measure.Real

/-! # Error envelopes and exceptional events

The linear tail is taken under the original law. The exceptional set
is charged only once even when many outputs use it. These measure
inequalities apply to outer measures as well as measurable events.
-/

namespace RSFBase.NoiseAnalysis
open MeasureTheory
variable {Ω E I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ]

theorem fail_two {bad a b : Set Ω} (h : ∀ ω, ω ∉ a → ω ∉ b → ω ∉ bad) :
    μ.real bad ≤ μ.real a + μ.real b := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hn
  exact h ω (fun ha => hn (.inl ha)) (fun hb => hn (.inr hb)) hω

theorem fail_three {bad a b c : Set Ω} (h : ∀ ω, ω ∉ a → ω ∉ b → ω ∉ c → ω ∉ bad) :
    μ.real bad ≤ μ.real a + μ.real b + μ.real c := by
  refine (fail_two μ (a := a ∪ b) (b := c) ?_).trans
    (add_le_add_left (measureReal_union_le _ _) _)
  exact fun ω hn => h ω (fun ha => hn (.inl ha)) (fun hb => hn (.inr hb))

theorem ApproxOn.tail {G : Set Ω} {e L : Ω → E} {d : ℝ} (h : ApproxOn G e L d) (t : ℝ) :
    μ.real {ω | t + d < ‖e ω‖} ≤ μ.real Gᶜ + μ.real {ω | t < ‖L ω‖} := by
  apply fail_two μ
  intro ω hG ht
  exact not_lt.mpr (h.norm_le (not_not.mp hG) (le_of_not_gt ht))

theorem many_outputs {G : Set Ω} (D : Finset I) (bad : Set Ω) (fail : I → Set Ω)
    (h : ∀ ω ∈ G, ω ∈ bad → ∃ i ∈ D, ω ∈ fail i) :
    μ.real bad ≤ μ.real Gᶜ + ∑ i ∈ D, μ.real (fail i) := by
  refine (fail_two μ (a := Gᶜ) (b := ⋃ i ∈ D, fail i) ?_).trans
    (add_le_add_right (measureReal_biUnion_finset_le D fail) _)
  intro ω hω hn hb
  obtain ⟨i, hi, hm⟩ := h ω (not_not.mp hω) hb
  exact hn (Set.mem_iUnion₂.mpr ⟨i, hi, hm⟩)

end RSFBase.NoiseAnalysis

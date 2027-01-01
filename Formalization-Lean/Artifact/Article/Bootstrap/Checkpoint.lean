import Artifact.Support.NoiseAnalysis.MomentTests
import Artifact.Article.Bootstrap.ProductLink

/-! # Failure at one checkpoint and errors entering the next (L54, U29) -/

noncomputable section
namespace RSF
open RSFBase.NoiseAnalysis MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem invalid_checkpoint (C V H Z : Set Ω) {b : ℝ} (hb : μ.real (C ∩ V ∩ H) ≤ b) :
    μ.real (C ∩ V ∩ Hᶜ ∩ Zᶜ)ᶜ ≤ μ.real (Cᶜ ∪ Vᶜ) + b + μ.real (C ∩ V ∩ Hᶜ ∩ Z) := by
  refine (fail_three μ (a := Cᶜ ∪ Vᶜ) (b := C ∩ V ∩ H) (c := C ∩ V ∩ Hᶜ ∩ Z) ?_).trans
    (add_le_add (add_le_add le_rfl hb) le_rfl)
  intro ω hx hy hz hbad
  have hcv : ω ∈ C ∩ V :=
    ⟨Classical.byContradiction fun h => hx (.inl h), Classical.byContradiction fun h => hx (.inr h)⟩
  have hch : ω ∈ C ∩ V ∩ Hᶜ := ⟨hcv, fun h => hy ⟨hcv,h⟩⟩
  exact hbad ⟨hch, fun h => hz ⟨hch,h⟩⟩

theorem checkpoint_failure (C V H Z : Set Ω) {b : ℝ} (hb : μ.real (C ∩ V ∩ H) ≤ b)
    (D : Finset I) (p : ℝ) (e : I → Ω → ℂ) (B : Ω → ℝ)
    (hB : ∀ ω ∈ C ∩ V ∩ Hᶜ ∩ Zᶜ, ∀ i ∈ D, ‖e i ω‖ ≤ B ω)
    (hi : ∀ i ∈ D, Integrable ((C ∩ V ∩ Hᶜ ∩ Zᶜ).indicator fun ω => ‖e i ω‖ ^ 2) μ) :
    let G := C ∩ V ∩ Hᶜ ∩ Zᶜ
    μ.real {ω | ∃ i ∈ D, (2:ℝ) ^ (-p) < ‖e i ω‖} ≤
      μ.real (Cᶜ ∪ Vᶜ) + b + μ.real (C ∩ V ∩ Hᶜ ∩ Z) +
      min (μ.real (G ∩ {ω | (2:ℝ) ^ (-p) < B ω}))
        ((2:ℝ) ^ (2 * p) * ∑ i ∈ D, restrictedSecond μ G (e i)) := by
  intro G
  let F := {ω | ∃ i ∈ D, (2:ℝ) ^ (-p) < ‖e i ω‖}
  refine (fail_two μ (a := Gᶜ) (b := G ∩ F)
    (fun _ hn hm hw => hm ⟨not_not.mp hn, hw⟩)).trans
      (add_le_add (invalid_checkpoint _ _ _ _ hb) (le_min ?_ ?_))
  · refine measureReal_mono ?_ (measure_ne_top μ _)
    rintro ω ⟨hg, i, hi', h⟩
    exact ⟨hg, h.trans_le (hB ω hg i hi')⟩
  · refine (all_moment_tests D G e hi (by positivity : 0 < (2:ℝ) ^ (-p))).trans_eq ?_
    have ht : ((2:ℝ) ^ p) ^ 2 = (2:ℝ) ^ (2 * p) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Nat.cast_ofNat, mul_comm p]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow, div_inv_eq_mul, ht, mul_comm]

end RSF

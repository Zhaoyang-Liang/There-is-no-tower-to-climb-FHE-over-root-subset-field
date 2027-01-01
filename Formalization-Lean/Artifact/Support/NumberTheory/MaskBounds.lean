import Artifact.Support.NumberTheory.SlotTolerance
import Artifact.Support.Analysis.MaskScale
import Mathlib.Data.Set.Finite.Lemmas

/-! # Exact minimizers of a mask on archimedean coordinates -/

noncomputable section
namespace RSFBase
open NumberField
open scoped ComplexConjugate Classical

variable {K : Type*} [Field K] [NumberField K] {A : Subalgebra ℤ K}
variable (D : Finset (K →+* ℂ))

/-- All embeddings above an active place must approximate one. -/
def MaskFeasible (Δ ε : ℝ) (x : A) : Prop :=
  ∀ σ ∈ D, ‖σ x.val / Δ - 1‖ ≤ ε

/-- Both embeddings over a complex place give the same absolute value. -/
def inactivePeak (hi : Dᶜ.Nonempty) (Δ : ℝ) (x : A) : ℝ :=
  Dᶜ.sup' hi (fun σ => ‖σ x.val / Δ‖)

variable {D} {Δ ε : ℝ} {x : A}

theorem inactivePeak_nonneg (hi : Dᶜ.Nonempty) (Δ : ℝ) (x : A) :
    0 ≤ inactivePeak D hi Δ x := by
  obtain ⟨σ, hσ⟩ := hi
  exact (norm_nonneg _).trans (Finset.le_sup' (fun τ : K →+* ℂ => ‖τ x.val / (Δ : ℂ)‖) hσ)

omit [NumberField K] in
theorem MaskFeasible.active_norm_le (h : MaskFeasible D Δ ε x) (hΔ : 0 < Δ)
    (σ : K →+* ℂ) (hσ : σ ∈ D) : ‖σ x.val‖ ≤ Δ * (1 + ε) := by
  have hb : ‖σ x.val / Δ‖ ≤ 1 + ε := by
    calc
      _ ≤ ‖σ x.val / Δ - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ ε + 1 := add_le_add (h σ hσ) (le_of_eq norm_one)
      _ = _ := add_comm _ _
  rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ,
    div_le_iff₀ hΔ, mul_comm (1 + ε)] at hb

theorem inactive_norm_le (hi : Dᶜ.Nonempty) (hΔ : 0 < Δ) (x : A)
    (σ : K →+* ℂ) (hσ : σ ∈ Dᶜ) : ‖σ x.val‖ ≤ Δ * inactivePeak D hi Δ x := by
  have hb := Finset.le_sup' (s := Dᶜ) (fun τ : K →+* ℂ => ‖τ x.val / (Δ : ℂ)‖) hσ
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, div_le_iff₀ hΔ,
    mul_comm _ Δ] at hb
  exact hb

theorem IsOrderIn.mask_lower (hA : IsOrderIn A) (hd : D.Nonempty)
    (hi : Dᶜ.Nonempty) (hΔ : 0 < Δ) (hε : 0 < ε) (he : ε < 1) (h : MaskFeasible D Δ ε x) :
    maskConstant D.card Dᶜ.card 1 (1+ε) * maskRate (Fintype.card (K →+* ℂ)) Dᶜ.card Δ ≤
      inactivePeak D hi Δ x := by
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨σ, hσ⟩ := hd
    exact he.not_ge (by simpa using h σ hσ)
  apply mask_balance_lower (Finset.card_add_card_compl D)
    (Finset.card_pos.mpr hi).ne' zero_lt_one (by positivity) hΔ (inactivePeak_nonneg hi Δ x)
  apply (hA.one_le_prod_norm hx).trans
  rw [← Finset.prod_mul_prod_compl D]
  have ha := Finset.prod_le_prod (s := D) (fun σ _ => norm_nonneg (σ x.val))
    (fun σ hσ => h.active_norm_le hΔ σ hσ)
  have hb := Finset.prod_le_prod (s := Dᶜ) (fun σ _ => norm_nonneg (σ x.val))
    (inactive_norm_le hi hΔ x)
  rw [Finset.prod_const] at ha hb
  exact mul_le_mul ha hb (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

theorem mask_upper {C : ℝ} (hC : 0 < C)
    (hc : ∀ δ : (K →+* ℂ) → ℝ, (∀ σ, δ (conjEmbedding σ) = δ σ) →
      (∀ σ, 0 < δ σ) → C ≤ ∏ σ, δ σ → SlotCover A δ)
    (hconj : ∀ σ, conjEmbedding σ ∈ D ↔ σ ∈ D) (hi : Dᶜ.Nonempty)
    (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∃ x : A, MaskFeasible D Δ ε x ∧ inactivePeak D hi Δ x ≤
      maskConstant D.card Dᶜ.card C ε * maskRate (Fintype.card (K →+* ℂ)) Dᶜ.card Δ := by
  let U := maskConstant D.card Dᶜ.card C ε * maskRate (Fintype.card (K →+* ℂ)) Dᶜ.card Δ
  have hU := mul_pos (maskConstant_pos D.card Dᶜ.card hC hε)
    (maskRate_pos (Fintype.card (K →+* ℂ)) Dᶜ.card hΔ)
  let δ := fun σ : K →+* ℂ => if σ ∈ D then Δ * ε else Δ * U
  have hprod : C ≤ ∏ σ, δ σ := by
    rw [← Finset.prod_mul_prod_compl D]
    have ha : ∏ σ ∈ D, δ σ = (Δ * ε) ^ D.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun σ hσ => ite_eq_left hσ
    have hb : ∏ σ ∈ Dᶜ, δ σ = (Δ * U) ^ Dᶜ.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun σ hσ => ite_eq_right (Finset.mem_compl.mp hσ)
    rw [ha, hb]
    exact (mask_balance (Finset.card_add_card_compl D) (Finset.card_pos.mpr hi).ne' hC hε hΔ).ge
  have hcov := hc δ (fun σ => by simp only [δ, hconj]) (fun σ =>
    by unfold δ; split; exact mul_pos hΔ hε; exact mul_pos hΔ hU) hprod
  obtain ⟨x, hx⟩ := hcov (fun σ => if σ ∈ D then (Δ : ℂ) else 0)
    (fun σ => by simp only [hconj]; split <;> simp)
  refine ⟨x, ?_, (Finset.sup'_le_iff hi _).mpr ?_⟩
  · intro σ hσ
    have hh := hx σ
    simp only [hσ, ite_true, δ] at hh
    have hn := Complex.ofReal_ne_zero.mpr hΔ.ne'
    rw [show σ x.val / Δ - 1 = (σ x.val - Δ) / Δ by field_simp, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hΔ, div_le_iff₀ hΔ, mul_comm ε]
    exact hh
  · intro σ hσ
    change ‖σ x.val / Δ‖ ≤ U
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, div_le_iff₀ hΔ, mul_comm U]
    simpa only [δ, ite_eq_right (Finset.mem_compl.mp hσ), sub_zero] using hx σ

end RSFBase

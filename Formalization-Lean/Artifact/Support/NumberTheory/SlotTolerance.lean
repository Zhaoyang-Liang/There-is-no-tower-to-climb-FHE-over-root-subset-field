import Artifact.Support.NumberTheory.SlotCover

/-! # Scaled covering with weighted geometric mean of the tolerances -/

noncomputable section
namespace RSFBase
open NumberField
open scoped ComplexConjugate Classical

variable {K : Type*} [Field K] [NumberField K] {A : Subalgebra ℤ K}

/-- Each real place has weight one and each conjugate pair weight two. -/
def slotMean (ε : InfinitePlace K → ℝ) : ℝ :=
  ∏ w, ε w ^ ((w.mult : ℝ) / Fintype.card (K →+* ℂ))

theorem slotMean_pos {ε : InfinitePlace K → ℝ} (he : ∀ w, 0 < ε w) :
    0 < slotMean ε :=
  Finset.prod_pos (fun w _ => Real.rpow_pos_of_pos (he w) _)

theorem slotMean_pow {ε : InfinitePlace K → ℝ} (he : ∀ w, 0 < ε w) :
    slotMean ε ^ Fintype.card (K →+* ℂ) = ∏ σ : K →+* ℂ, ε (InfinitePlace.mk σ) := by
  rw [slotMean, ← Finset.prod_pow, prod_embeddings_eq_places]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hn : (Fintype.card (K →+* ℂ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Real.rpow_mul_natCast (he w).le, div_mul_cancel₀ _ hn, Real.rpow_natCast]

/-- Covering the decoded messages at scale Δ. Each target assigns a complex
number to every embedding and takes conjugate values at conjugate embeddings. -/
def DecodedCover (A : Subalgebra ℤ K) (Δ : ℝ) (ε : InfinitePlace K → ℝ) : Prop :=
  ∀ y : (K →+* ℂ) → ℂ, (∀ σ, y (conjEmbedding σ) = conj (y σ)) →
    ∃ μ : A, ∀ σ : K →+* ℂ, ‖σ μ.val / Δ - y σ‖ ≤ ε (InfinitePlace.mk σ)

omit [NumberField K] in
theorem decodedCover_iff {Δ : ℝ} (hΔ : 0 < Δ) (ε : InfinitePlace K → ℝ) :
    DecodedCover A Δ ε ↔ SlotCover A (fun σ => Δ * ε (InfinitePlace.mk σ)) := by
  have hn : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have aux (x y : ℂ) (r : ℝ) : ‖x / Δ - y‖ ≤ r ↔ ‖x - Δ * y‖ ≤ Δ * r := by
    rw [show x / Δ - y = (x - Δ * y) / Δ by field_simp, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hΔ, div_le_iff₀ hΔ, mul_comm r]
  constructor
  · intro hc y hy
    obtain ⟨μ, hμ⟩ := hc (fun σ => y σ / Δ) (fun σ => by simp [hy])
    refine ⟨μ, fun σ => ?_⟩
    simpa only [mul_div_cancel₀ _ hn] using (aux _ _ _).mp (hμ σ)
  · intro hc y hy
    obtain ⟨μ, hμ⟩ := hc (fun σ => Δ * y σ) (fun σ => by simp [hy])
    exact ⟨μ, fun σ => (aux _ _ _).mpr (hμ σ)⟩

/-- The lower constant 1/2 works for every order. The upper constant
depends only on the order and its uniform covering radius. -/
theorem IsOrderIn.slot_tolerances (hA : IsOrderIn A) {B : ℝ}
    (hB : 0 < B) (hc : SlotCover A (fun _ => B)) :
    ∃ C : ℝ, 1 / 2 ≤ C ∧ ∀ Δ : ℝ, 0 < Δ → ∀ ε : InfinitePlace K → ℝ,
      (∀ w, 0 < ε w) →
      (DecodedCover A Δ ε → 1 / 2 ≤ Δ * slotMean ε) ∧
      (C ≤ Δ * slotMean ε → DecodedCover A Δ ε) := by
  obtain ⟨c, hc0, hu⟩ := hA.slotCover_upper hB hc
  let N := Fintype.card (K →+* ℂ)
  have hn : N ≠ 0 := Fintype.card_ne_zero
  refine ⟨max (1 / 2) (c ^ (N : ℝ)⁻¹), le_max_left _ _, ?_⟩
  intro Δ hΔ ε hε
  rw [decodedCover_iff hΔ]
  have hp := mul_pos hΔ (slotMean_pos hε)
  have he : (Δ * slotMean ε) ^ N = ∏ σ : K →+* ℂ, (Δ * ε (InfinitePlace.mk σ)) := by
    rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, slotMean_pow hε]
  constructor
  · intro h
    apply (pow_le_pow_iff_left₀ (by norm_num) hp.le hn).mp
    rw [he]
    exact hA.slotCover_lower h
  · intro h
    refine hu _ (fun σ => ?_) (fun σ => mul_pos hΔ (hε _)) ?_
    · rw [show InfinitePlace.mk (conjEmbedding σ) = InfinitePlace.mk σ from
        InfinitePlace.mk_conjugate_eq σ]
    · have hlo : c ^ (N : ℝ)⁻¹ ≤ Δ * slotMean ε := (le_max_right _ _).trans h
      have hr := pow_le_pow_left₀ (Real.rpow_pos_of_pos hc0 _).le hlo N
      rwa [Real.rpow_inv_natCast_pow hc0.le hn, he] at hr

end RSFBase

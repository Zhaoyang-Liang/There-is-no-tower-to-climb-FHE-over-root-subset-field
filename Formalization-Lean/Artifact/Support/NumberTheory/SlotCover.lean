import Artifact.Support.NumberTheory.EmbeddingProduct
import Artifact.Support.NumberTheory.OrderUnitLog

/-! # Nonuniform archimedean approximation by a number field order -/

noncomputable section
namespace RSFBase
open NumberField
open scoped ComplexConjugate Classical

variable {K : Type*} [Field K] [NumberField K] {A : Subalgebra ℤ K}

/-- Conjugation as a permutation of the complex embeddings. -/
abbrev conjEmbedding (σ : K →+* ℂ) : K →+* ℂ :=
  Complex.conjAe.toRingEquiv.toRingHom.comp σ

omit [NumberField K] in
@[simp] theorem conjEmbedding_apply (σ : K →+* ℂ) (x : K) :
    conjEmbedding σ x = conj (σ x) := rfl

/-- Every target in the real image can be approximated within the given radii. -/
def SlotCover (A : Subalgebra ℤ K) (δ : (K →+* ℂ) → ℝ) : Prop :=
  ∀ y : (K →+* ℂ) → ℂ, (∀ σ, y (conjEmbedding σ) = conj (y σ)) →
    ∃ μ : A, ∀ σ : K →+* ℂ, ‖σ μ.val - y σ‖ ≤ δ σ

/-- The center 1/2 already forces a positive lower bound on the product.
The obstruction is the nonzero algebraic integer 2μ - 1. -/
theorem IsOrderIn.slotCover_lower (hA : IsOrderIn A) {δ : (K →+* ℂ) → ℝ}
    (hc : SlotCover A δ) :
    (1 / 2 : ℝ) ^ Fintype.card (K →+* ℂ) ≤ ∏ σ, δ σ := by
  obtain ⟨x, hx⟩ := hc (fun _ => 1 / 2) (fun _ => by rw [map_div₀,map_one,map_ofNat])
  have ht : 1 ≤ ∏ σ : K →+* ℂ, (2 * δ σ) := by
    apply (hA.one_le_prod_norm (hA.two_mul_sub_one_ne_zero x)).trans
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun σ _ => ?_
    have he : σ ((2 * x - 1 : A) : K) = (2 : ℂ) * (σ x.val - 1 / 2) := by
      change (σ.comp A.val.toRingHom) (2 * x - 1) = _
      rw [map_sub, map_mul, map_ofNat, map_one]
      change 2 * σ x.val - 1 = _
      ring
    rw [he, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hx σ) (by norm_num)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at ht
  rw [div_pow, one_pow, div_le_iff₀ (by positivity), mul_comm]
  exact ht

omit [NumberField K] in
/-- A compatible target can be divided by a unit, approximated with one
uniform radius, then multiplied back. -/
theorem SlotCover.mul_unit {B : ℝ} (hc : SlotCover A (fun _ => B))
    {δ : (K →+* ℂ) → ℝ} (u : Aˣ) (hu : ∀ σ : K →+* ℂ, ‖σ u.val.val‖ * B ≤ δ σ) :
    SlotCover A δ := by
  intro y hy
  have h0 (σ : K →+* ℂ) : σ u.val.val ≠ 0 :=
    (map_ne_zero σ).mpr (mt A.coe_eq_zero.mp u.ne_zero)
  obtain ⟨x, hx⟩ := hc (fun σ => y σ / σ u.val.val)
    (fun σ => by simp only [hy, conjEmbedding_apply, map_div₀])
  refine ⟨u.val * x, fun σ => ?_⟩
  have he : σ ((u.val * x : A) : K) - y σ =
      σ u.val.val * (σ x.val - y σ / σ u.val.val) := by
    rw [Subalgebra.coe_mul, map_mul, mul_sub, mul_div_cancel₀ _ (h0 σ)]
  rw [he, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hx σ) (norm_nonneg _)).trans (hu σ)

/-- Dirichlet's theorem upgrades any uniform covering radius to a bound
depending only on the product of the prescribed conjugate radii. -/
theorem IsOrderIn.slotCover_upper (hA : IsOrderIn A) {B : ℝ}
    (hB : 0 < B) (hc : SlotCover A (fun _ => B)) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : (K →+* ℂ) → ℝ,
      (∀ σ, δ (conjEmbedding σ) = δ σ) → (∀ σ, 0 < δ σ) →
      C ≤ ∏ σ, δ σ → SlotCover A δ := by
  obtain ⟨c, hc0, h⟩ := hA.exists_unit_norm_le
  refine ⟨c * B ^ Fintype.card (K →+* ℂ), by positivity, ?_⟩
  intro δ hδ hp hprod
  obtain ⟨u, hu⟩ := h (fun σ => δ σ / B) (fun σ => congrArg (· / B) (hδ σ))
    (fun σ => div_pos (hp σ) hB) (by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, le_div_iff₀ (by positivity)]
      exact hprod)
  exact hc.mul_unit u (fun σ => (le_div_iff₀ hB).mp (hu σ))

end RSFBase

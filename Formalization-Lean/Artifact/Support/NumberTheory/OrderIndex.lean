import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! # Index and discriminant of an order in a number field -/

noncomputable section
namespace RSFBase
open Module NumberField
open scoped nonZeroDivisors

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [NumberField K]

/-- A full order has discriminant equal to its squared additive index times
the field discriminant. The inclusion is specified explicitly. -/
theorem order_discr_eq_index_sq_mul_discr (A : Subalgebra ℤ K) [IsFractionRing A K]
    (b : Basis I ℤ A) (i : A →ₐ[ℤ] 𝓞 K) (hi : ∀ x : A, (i x : K) = x.val) :
    Algebra.discr ℤ b =
      (Nat.card ((𝓞 K) ⧸ i.toLinearMap.range) : ℤ) ^ 2 * NumberField.discr K := by
  let _ : Module.Finite ℤ A := Module.Finite.of_basis b
  let _ : Module.Free ℤ A := Module.Free.of_basis b
  have ht (x : A) : Algebra.trace ℤ A x = Algebra.trace ℤ (𝓞 K) (i x) := by
    apply FaithfulSMul.algebraMap_injective ℤ ℚ
    rw [← Algebra.trace_localization (Sₘ := K) ℤ ℤ⁰ x,
      ← Algebra.trace_localization (Sₘ := K) ℤ ℤ⁰ (i x)]
    change Algebra.trace ℚ K x.val = Algebra.trace ℚ K (i x : K)
    rw [hi]
  have hd : Algebra.discr ℤ b = Algebra.discr ℤ (i ∘ b) := by
    rw [Algebra.discr_def, Algebra.discr_def]
    congr 1
    ext u v
    rw [Algebra.traceMatrix_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Algebra.traceForm_apply, ht, map_mul]
    rfl
  have hinj : Function.Injective i.toLinearMap := by
    intro x y he
    exact Subtype.ext ((hi x).symm.trans ((congrArg (fun z : 𝓞 K => (z : K)) he).trans (hi y)))
  let B := b.map (LinearEquiv.ofInjective i.toLinearMap hinj)
  let c := (RingOfIntegers.basis K).reindex
    ((NumberField.integralBasis K).indexEquiv (b.localizationLocalization ℚ ℤ⁰ K))
  have hdet := Submodule.natAbs_det_basis_change c i.toLinearMap.range B
  have he : Subtype.val ∘ B = i ∘ b := by
    rw [Basis.coe_map]
    rfl
  rw [he, Basis.det_apply] at hdet
  rw [hd, ← hdet, Int.natAbs_sq, ← NumberField.discr_eq_discr K c,
    ← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]

/-- Once a proposed order discriminant is split into an index square and a
signed factor, computing either the index or the field discriminant suffices. -/
theorem order_index_eq_iff_discr_eq (A : Subalgebra ℤ K) [IsFractionRing A K]
    (b : Basis I ℤ A) (i : A →ₐ[ℤ] 𝓞 K) (hi : ∀ x : A, (i x : K) = x.val)
    {c : ℕ} {d : ℤ} (hc : 0 < c) (hd : Algebra.discr ℤ b = (c : ℤ) ^ 2 * d) :
    Nat.card ((𝓞 K) ⧸ i.toLinearMap.range) = c ↔ NumberField.discr K = d := by
  rw [order_discr_eq_index_sq_mul_discr A b i hi] at hd
  constructor
  · intro he
    rw [he] at hd
    exact mul_left_cancel₀ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hc.ne')) hd
  · intro he
    rw [← he] at hd
    have heq := mul_right_cancel₀ (NumberField.discr_ne_zero K) hd
    exact Int.ofNat_inj.mp ((sq_eq_sq₀ (Int.natCast_nonneg _) (Int.natCast_nonneg _)).mp heq)

/-- An order equals the full ring of integers exactly when its additive
index under the given inclusion is one. -/
theorem order_eq_integralClosure_iff_card_eq_one {K : Type*} [Field K]
    (A : Subalgebra ℤ K) (i : A →ₐ[ℤ] 𝓞 K) (hi : ∀ x : A, (i x : K) = x.val) :
    A = integralClosure ℤ K ↔ Nat.card ((𝓞 K) ⧸ i.toLinearMap.range) = 1 := by
  rw [Nat.card_eq_one_iff_unique, Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top,
    and_iff_left (inferInstance : Nonempty ((𝓞 K) ⧸ i.toLinearMap.range))]
  constructor
  · intro h y
    have hx : (y : K) ∈ A := by rw [h]; exact y.property
    exact ⟨⟨_, hx⟩, Subtype.ext (hi _)⟩
  · intro hs
    ext x
    constructor
    · intro hx
      have hy : (i ⟨x, hx⟩ : K) ∈ integralClosure ℤ K := (i ⟨x, hx⟩).property
      rwa [hi] at hy
    · intro hx
      obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
      have h : y.val = x :=
        (hi y).symm.trans (congrArg (fun a : 𝓞 K => (a : K)) hy)
      exact h ▸ y.property

end RSFBase

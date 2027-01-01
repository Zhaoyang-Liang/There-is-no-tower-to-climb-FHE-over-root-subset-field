import Artifact.Support.NumberTheory.Order
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-! # Products of archimedean sizes in a number field -/

noncomputable section
namespace RSFBase
open NumberField
open scoped ComplexConjugate Classical

variable {K : Type*} [Field K] [NumberField K]

/-- Writing a product once per embedding gives a real place one factor
and each nonreal conjugate pair two factors. -/
theorem prod_embeddings_eq_places (f : InfinitePlace K → ℝ) :
    (∏ σ : K →+* ℂ, f (InfinitePlace.mk σ)) =
      ∏ w : InfinitePlace K, f w ^ w.mult := by
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ => ?_
  have he : ∀ σ ∈ Finset.univ.filter (fun τ : K →+* ℂ => InfinitePlace.mk τ = w),
      f (InfinitePlace.mk σ) = f w := by
    intro σ h
    rw [(Finset.mem_filter.mp h).2]
  rw [Finset.prod_congr rfl he, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem prod_embedding_norm (x : K) :
    (∏ σ : K →+* ℂ, ‖σ x‖) = |(Algebra.norm ℚ x : ℝ)| := by
  have h := prod_embeddings_eq_places (K := K) (fun w => w x)
  rw [InfinitePlace.prod_eq_abs_norm] at h
  simpa only [InfinitePlace.apply, Rat.cast_abs] using h

variable {A : Subalgebra ℤ K}

theorem IsOrderIn.one_le_prod_norm (hA : IsOrderIn A) {x : A} (hx : x ≠ 0) :
    1 ≤ ∏ σ : K →+* ℂ, ‖σ (x : K)‖ := by
  obtain ⟨i, hi, _⟩ := hA
  have hix : i x ≠ 0 := fun h => hx (Subtype.ext (by rw [← hi, h]; rfl))
  rw [prod_embedding_norm, ← hi x, ← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hix)

theorem IsOrderIn.two_mul_sub_one_ne_zero (hA : IsOrderIn A) (x : A) : 2 * x - 1 ≠ 0 := by
  intro h
  have hx : x ≠ 0 := fun hx => by simp [hx] at h
  have hle := hA.one_le_prod_norm hx
  have he (σ : K →+* ℂ) : ‖σ (x : K)‖ = 1 / 2 := by
    have hh := congrArg (σ.comp A.val.toRingHom) (sub_eq_zero.mp h)
    simp only [map_mul, map_ofNat, map_one, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Subalgebra.coe_val] at hh
    have hh' : σ (x : K) = 1 / 2 := (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
      (by rw [mul_comm, hh])
    rw [hh']
    norm_num
  simp only [he, Finset.prod_const, Finset.card_univ] at hle
  exact (not_lt_of_ge hle) (pow_lt_one₀ (by norm_num) (by norm_num) Fintype.card_ne_zero)

end RSFBase

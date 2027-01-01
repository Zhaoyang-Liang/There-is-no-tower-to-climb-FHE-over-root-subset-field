import Artifact.Support.NumberTheory.Order
import Artifact.Support.NumberTheory.UnitLog

/-! # Uniform unit bounds for orders of finite additive index -/

namespace RSFBase
open NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {A : Subalgebra ℤ K}

/-- One positive power of every unit of the maximal order is a unit of A.
Reduce modulo n times the maximal order, where n is the additive index of A. -/
theorem IsOrderIn.exists_unit_power (hA : IsOrderIn A) :
    ∃ q : ℕ, 0 < q ∧ ∀ u : (𝓞 K)ˣ, ∃ v : Aˣ, v.val.val = (u.val : K) ^ q := by
  obtain ⟨i, hi, hfin⟩ := hA
  let M := i.toLinearMap.range
  let n := Nat.card ((𝓞 K) ⧸ M)
  have hn : 0 < n := Nat.card_pos
  have hm (x : 𝓞 K) : (n : 𝓞 K) * x ∈ M := by
    rw [← nsmul_eq_mul, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul]
    exact card_nsmul_eq_zero'
  let I := Ideal.span {(n : 𝓞 K)}
  have hI : I ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn.ne')
  let _ : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  let q := Nat.card (𝓞 K ⧸ I)ˣ
  have hpow (u : (𝓞 K)ˣ) : ∃ a : A, i a = (u ^ q).val := by
    let g := Units.map (Ideal.Quotient.mk I).toMonoidHom
    have he : Ideal.Quotient.mk I (u ^ q).val = Ideal.Quotient.mk I 1 := by
      rw [map_one]
      change (g (u ^ q)).val = 1
      rw [map_pow, show g u ^ q = 1 from pow_card_eq_one', Units.val_one]
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (hm x)
    change i a = _ at ha
    exact ⟨a + 1, by rw [map_add, map_one, ha, ← hx, sub_add_cancel]⟩
  refine ⟨q, Nat.card_pos, fun u => ?_⟩
  obtain ⟨a, ha⟩ := hpow u
  obtain ⟨b, hb⟩ := hpow u⁻¹
  have hinj : Function.Injective i := by
    intro x y h
    exact Subtype.ext ((hi x).symm.trans ((congrArg (fun z : 𝓞 K => (z : K)) h).trans (hi y)))
  have hab : a * b = 1 := by
    apply hinj
    rw [map_mul, ha, hb, inv_pow, Units.mul_inv, map_one]
  refine ⟨⟨a, b, hab, (mul_comm _ _).trans hab⟩, ?_⟩
  change a.val = _
  rw [← hi, ha, Units.val_pow_eq_pow_val]
  exact map_pow (algebraMap (𝓞 K) K) _ _

/-- The logarithms of units of an arbitrary order still have finite covering
radius in the conjugation-invariant zero-sum hyperplane. -/
theorem IsOrderIn.exists_unit_log_approximation (hA : IsOrderIn A) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x : (K →+* ℂ) → ℝ,
      (∀ σ, x (Complex.conjAe.toRingEquiv.toRingHom.comp σ) = x σ) →
      (∑ σ, x σ) = 0 → ∃ v : Aˣ, ∀ σ : K →+* ℂ,
        |Real.log ‖σ v.val.val‖ - x σ| ≤ ρ := by
  obtain ⟨q, hq, hpow⟩ := hA.exists_unit_power
  obtain ⟨r, hr, h⟩ := RSFBase.exists_unit_log_approximation K
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨(q : ℝ) * r, mul_nonneg hq'.le hr, ?_⟩
  intro x hc hx
  obtain ⟨u, hu⟩ := h (fun σ => x σ / q) (fun σ => by rw [hc])
    (by rw [← Finset.sum_div, hx, zero_div])
  obtain ⟨v, hv⟩ := hpow u
  refine ⟨v, fun σ => ?_⟩
  rw [hv, map_pow, norm_pow, Real.log_pow]
  calc
    _ = |(q : ℝ) * (Real.log ‖σ (u.val : K)‖ - x σ / q)| := by
      rw [mul_sub, mul_div_cancel₀ _ hq'.ne']
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos hq']
      exact mul_le_mul_of_nonneg_left (hu σ) hq'.le

/-- A single product threshold suffices for simultaneous upper bounds at
all embeddings. Every complex conjugate is included separately. -/
theorem IsOrderIn.exists_unit_norm_le (hA : IsOrderIn A) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : (K →+* ℂ) → ℝ,
      (∀ σ, δ (Complex.conjAe.toRingEquiv.toRingHom.comp σ) = δ σ) →
      (∀ σ, 0 < δ σ) → C ≤ ∏ σ, δ σ →
        ∃ u : Aˣ, ∀ σ : K →+* ℂ, ‖σ u.val.val‖ ≤ δ σ := by
  obtain ⟨r, _, h⟩ := hA.exists_unit_log_approximation
  let N : ℝ := Fintype.card (K →+* ℂ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨Real.exp (N * r), Real.exp_pos _, ?_⟩
  intro δ hc hp hprod
  let μ := (∑ σ, Real.log (δ σ)) / N
  have hr : r ≤ μ := by
    have hlog := Real.log_le_log (Real.exp_pos _) hprod
    rw [Real.log_exp, Real.log_prod (fun σ _ => (hp σ).ne'), mul_comm] at hlog
    exact (le_div_iff₀ hN).mpr hlog
  let y (σ : K →+* ℂ) := Real.log (δ σ) - μ
  have hy : ∑ σ, y σ = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hN.ne').symm
  obtain ⟨u, hu⟩ := h y (fun σ => by simp only [y, hc]) hy
  refine ⟨u, fun σ => ?_⟩
  have hu0 : u.val.val ≠ (0 : K) := mt A.coe_eq_zero.mp u.ne_zero
  apply (Real.log_le_log_iff (norm_pos_iff.mpr ((map_ne_zero σ).mpr hu0)) (hp σ)).mp
  have hub := (abs_le.mp (hu σ)).2
  dsimp only [y] at hub
  linarith

end RSFBase

import Artifact.Support.NumberTheory.OrderIndex
import Artifact.Support.RootSubsetFields.Integrality
import Artifact.Article.Orders.OrderDiscriminant

/-! # Relation between the index of the coefficient order and the field discriminant -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields NumberField Polynomial

/-- The index and field discriminant assertions are equivalent once a signed
square-factor decomposition of the polynomial discriminant is fixed. This
does not by itself determine the quotient group or the index. -/
theorem coefficientRing_index_discr {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card) :
    let K := rootField (trinomial m) T
    let _ : NumberField K := NumberField.mk
    let A := coefficientRing (root (trinomial m)) T
    let n := (m - 2).choose (T.card - 1)
    ∃ i : A →ₐ[ℤ] 𝓞 K, (∀ x : A, (i x : K) = x.val) ∧
      Finite ((𝓞 K) ⧸ i.toLinearMap.range) ∧
      (intTrinomial m).discr ^ n =
        (Nat.card ((𝓞 K) ⧸ i.toLinearMap.range) : ℤ) ^ 2 * NumberField.discr K ∧
      ∀ (c : ℕ) (d : ℤ), 0 < c → (intTrinomial m).discr = (c : ℤ) ^ 2 * d →
        (Nat.card ((𝓞 K) ⧸ i.toLinearMap.range) = c ^ n ↔ NumberField.discr K = d ^ n) := by
  classical
  intro K inst A n
  let _ : IsFractionRing A K := coefficientRing_fraction _ _
  let _ : Module.Finite ℤ A := by
    refine coefficientRing_finite fun i _ => ⟨_, intTrinomial_monic hm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, intTrinomial_map]
    exact (Polynomial.mem_rootSet.mp i.property).2
  obtain ⟨i, hi, hfin⟩ := isOrderIn_of_finite_of_fractionRing A
  let b := Module.Free.chooseBasis ℤ A
  have hd := coefficientRing_discr hm hev T hk b
  refine ⟨i, hi, hfin, hd.symm.trans (order_discr_eq_index_sq_mul_discr A b i hi),
    fun c d hc he => order_index_eq_iff_discr_eq A b i hi (pow_pos hc n) ?_⟩
  rw [hd, he, mul_pow, Nat.cast_pow, pow_right_comm (c : ℤ) n 2]

end RSF

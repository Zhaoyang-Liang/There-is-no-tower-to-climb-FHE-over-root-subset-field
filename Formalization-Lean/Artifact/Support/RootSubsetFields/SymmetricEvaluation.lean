import Artifact.Support.RootSubsetFields.WeightedNeighborTrace
import Artifact.Support.RootSubsetFields.Elementary
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-! # Transporting symmetric integer representatives under root embeddings -/

namespace RootSubsetFields
open MvPolynomial

variable {ι E L : Type*} [Field E] [CharZero E] [Field L] [CharZero L] {k : ℕ}

/-- A symmetric integer polynomial evaluated in one order transports to
every tuple with the prescribed image of the subset polynomial. -/
theorem aeval_symmetric_of_coeffIn {α : ι → E} {T U : Finset ι}
    {x : Fin k → E} (hx : subsetPoly x Finset.univ = subsetPoly α T)
    {y : Fin k → L} (j : E →ₐ[ℚ] L)
    (hy : subsetPoly y Finset.univ = (subsetPoly α U).map j.toRingHom)
    (e : subsetField ℚ α T →ₐ[ℚ] L)
    (he : ∀ n, e (coeffIn ℚ α T n) = j ((subsetPoly α U).coeff n))
    {p : MvPolynomial (Fin k) ℤ} (hp : p.IsSymmetric)
    {z : coefficientRing α T} (hz : aeval x p = (z.val : E)) :
    aeval y p = e z.val := by
  let v : Fin k → subsetField ℚ α T :=
    fun i => (-1) ^ (i.val + 1) * coeffIn ℚ α T (k - (i.val + 1))
  have h₁ (i : Fin k) : aeval x (esymm (Fin k) ℤ (i.val + 1)) = (v i).val := by
    rw [aeval_esymm_eq_multiset_esymm]
    change subsetESymm x Finset.univ _ = _
    rw [subsetESymm_eq_coeff _ _ (by simp), hx, Finset.card_univ, Fintype.card_fin]
    rfl
  have h₂ (i : Fin k) : aeval y (esymm (Fin k) ℤ (i.val + 1)) = e (v i) := by
    rw [aeval_esymm_eq_multiset_esymm]
    change subsetESymm y Finset.univ _ = _
    rw [subsetESymm_eq_coeff _ _ (by simp), hy, Finset.card_univ, Fintype.card_fin,
      Polynomial.coeff_map]
    simp [v, he]
  obtain ⟨q, hq⟩ := (esymmAlgHom_fin_bijective ℤ k).2 ⟨p, hp⟩
  have hpq : aeval (fun i : Fin k => esymm (Fin k) ℤ (i.val + 1)) q = p :=
    (esymmAlgHom_apply q).symm.trans (congrArg Subtype.val hq)
  rw [← hpq, comp_aeval_apply] at hz ⊢
  have hqz : aeval v q = z.val := by
    apply (subsetField ℚ α T).val.injective
    change (subsetField ℚ α T).val.toRingHom.toIntAlgHom (aeval v q) = _
    rw [comp_aeval_apply]
    simp_rw [h₁] at hz
    exact hz
  simp_rw [h₂]
  rw [← hqz]
  exact (comp_aeval_apply v e.toRingHom.toIntAlgHom q).symm

/-- A tuple ordering the selected labels gives the prescribed polynomial. -/
theorem subsetPoly_ordered_of_embedding {α : ι → E} {U : Finset ι}
    (t : Fin k ≃ ↑U) (j : E →ₐ[ℚ] L) :
    subsetPoly (fun r => j (α (t r))) Finset.univ = (subsetPoly α U).map j.toRingHom := by
  simp only [subsetPoly, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  exact (t.prod_comp (fun i => Polynomial.X - Polynomial.C (j (α i.val)))).trans
    (Finset.prod_coe_sort U (fun i => Polynomial.X - Polynomial.C (j (α i))))

variable [Fintype ι] [DecidableEq ι]

/-- Replacing one slot of the tuple gives exactly the neighboring subset
polynomial. There is no sort or determinant sign in this statement. -/
theorem subsetPoly_update_of_embedding {α : ι → E} {U : Set.powersetCard ι k}
    (t : Fin k ≃ ↑U.val) (j : E →ₐ[ℚ] L) (r : Fin k) (l : (U.valᶜ : Finset ι)) :
    subsetPoly (Function.update (fun z => j (α (t z))) r (j (α l))) Finset.univ =
      (subsetPoly α (neighborSubset U (t r, l)).val).map j.toRingHom := by
  have hu : subsetPoly α U.val =
      (Polynomial.X - Polynomial.C (α (t r))) * subsetPoly α (U.val.erase (t r).val) :=
    (Finset.mul_prod_erase U.val (fun i => Polynomial.X - Polynomial.C (α i)) (t r).property).symm
  have hv : subsetPoly α (neighborSubset U (t r, l)).val =
      (Polynomial.X - Polynomial.C (α l)) * subsetPoly α (U.val.erase (t r).val) :=
    Finset.prod_insert (fun hi => (Finset.mem_compl.mp l.property) (Finset.mem_erase.mp hi).2)
  have he := subsetPoly_ordered_of_embedding (α := α) t j
  rw [hu, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    subsetPoly, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)] at he
  have he' := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (j (α (t r)))) he
  rw [hv, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    subsetPoly, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self,
    ← he']
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

end RootSubsetFields

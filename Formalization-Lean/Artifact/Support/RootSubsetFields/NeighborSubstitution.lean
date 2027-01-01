import Artifact.Support.RootSubsetFields.AdjacentOrder
import Artifact.Support.RootSubsetFields.FactorCoefficients

/-! # Substitution of an outside root for a selected root -/

noncomputable section

namespace RSFBase.TwoRoot

open Polynomial

variable {R : Type*} [CommRing R] (g h : R[X])

/-- Replace the factor X - u of g by X - v in the two-root algebra. -/
def replacement : (Quotient g h)[X] :=
  (X - C (generator g h true)) *
    (g.map (algebraMap R (Quotient g h)) /ₘ (X - C (generator g h false)))

/-- The division by X - u in the replacement has zero remainder. -/
theorem replacement_exact :
    (X - C (generator g h false)) *
      (g.map (algebraMap R (Quotient g h)) /ₘ (X - C (generator g h false))) =
        g.map (algebraMap R (Quotient g h)) := by
  have hu : aeval (generator g h false) g = 0 :=
    AdjoinRoot.aeval_algHom_eq_zero g
      (Algebra.TensorProduct.includeLeft : AdjoinRoot g →ₐ[R] Quotient g h)
  rw [X_sub_C_mul_divByMonic_eq_sub_modByMonic, modByMonic_X_sub_C_eq_C_eval,
    eval_map_algebraMap, hu, map_zero, sub_zero]

end RSFBase.TwoRoot

namespace RootSubsetFields

open Polynomial RSFBase

variable {ι E L : Type*} [Field E] [CharZero E] [Field L] [CharZero L]

/-- Under any coordinate evaluation sending the two generators to an inside
and an outside root, the replacement polynomial is the neighboring factor. -/
theorem map_replacement [DecidableEq ι] {R : Type*} [CommRing R] (g h : R[X])
    (α : ι → E) (U : Finset ι) {i l : ι} (hi : i ∈ U) (hl : l ∉ U)
    (j : E →ₐ[ℚ] L) (w : TwoRoot.Quotient g h →+* L)
    (hw : g.map (w.comp (algebraMap R (TwoRoot.Quotient g h))) =
      (subsetPoly α U).map j.toRingHom)
    (h₀ : w (TwoRoot.generator g h false) = j (α i))
    (h₁ : w (TwoRoot.generator g h true) = j (α l)) :
    (TwoRoot.replacement g h).map w =
      (subsetPoly α (insert l (U.erase i))).map j.toRingHom := by
  have hu : subsetPoly α U = (X - C (α i)) * subsetPoly α (U.erase i) :=
    (Finset.mul_prod_erase U (fun a => X - C (α a)) hi).symm
  have hv : subsetPoly α (insert l (U.erase i)) = (X - C (α l)) * subsetPoly α (U.erase i) :=
    Finset.prod_insert (fun hx => hl (Finset.mem_erase.mp hx).2)
  rw [TwoRoot.replacement, Polynomial.map_mul, Polynomial.map_divByMonic _ (monic_X_sub_C _),
    Polynomial.map_map, hw, hu, hv]
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, h₀, h₁,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]

variable (α : ι → E) (T : Finset ι) (g h : (coefficientRing α T)[X])
    (hg : g.map (algebraMap (coefficientRing α T) E) = subsetPoly α T)

set_option synthInstance.maxHeartbeats 100000 in
include hg in
/-- A map on the coefficients of g has the prescribed value on every element
of the order, even when that element has many polynomial representations. -/
theorem eval_neighborSubstitution [DecidableEq ι]
    (φ : coefficientRing α T →+* TwoRoot.Quotient g h)
    (hφ : g.map φ = TwoRoot.replacement g h)
    (j : E →ₐ[ℚ] L) (U : Finset ι) (e : subsetField ℚ α T →ₐ[ℚ] L)
    (he : ∀ n, e (coeffIn ℚ α T n) = j ((subsetPoly α U).coeff n))
    {i l : ι} (hi : i ∈ U) (hl : l ∉ U)
    (e' : subsetField ℚ α T →ₐ[ℚ] L)
    (he' : ∀ n, e' (coeffIn ℚ α T n) = j ((subsetPoly α (insert l (U.erase i))).coeff n))
    (w : TwoRoot.Quotient g h →+* L)
    (hw : ∀ x : coefficientRing α T, w (algebraMap _ _ x) = e x.val)
    (h₀ : w (TwoRoot.generator g h false) = j (α i))
    (h₁ : w (TwoRoot.generator g h true) = j (α l)) (x : coefficientRing α T) :
    w (φ x) = e' x.val := by
  let incl := algebraMap (coefficientRing α T) (subsetField ℚ α T)
  have hcomp : w.comp (algebraMap (coefficientRing α T) (TwoRoot.Quotient g h)) =
      e.toRingHom.comp incl := RingHom.ext hw
  suffices w.comp φ = e'.toRingHom.comp incl from DFunLike.congr_fun this x
  apply ext_of_map_factor_eq α T g hg
  rw [← Polynomial.map_map, hφ, map_factor_of_coeffIn α T g hg j _ e' he']
  exact map_replacement g h α U hi hl j w
    (by rw [hcomp]; exact map_factor_of_coeffIn α T g hg j U e he) h₀ h₁

include hg in
/-- If the coefficients of a polynomial in a larger ring are the images of those
of g under an embedding, that embedding factors through the polynomial's ring. -/
private theorem lift_factor_map {B : Type*} [CommRing B]
    (f : coefficientRing α T →+* E) (ψ : B →+* E) (hψ : Function.Injective ψ)
    (p : B[X]) (hp : p.map ψ = g.map f) :
    ∃! φ : coefficientRing α T →+* B, g.map φ = p := by
  let S := ψ.toIntAlgHom.range
  have hr : (⊤ : Subalgebra ℤ (coefficientRing α T)) ≤ S.comap f.toIntAlgHom := by
    rw [← factor_coeffs_generate α T g hg]
    apply Algebra.adjoin_le
    rintro _ ⟨n, rfl⟩
    refine ⟨p.coeff n, ?_⟩
    change ψ (p.coeff n) = f (g.coeff n)
    rw [← Polynomial.coeff_map, hp, Polynomial.coeff_map]
  let f' := f.toIntAlgHom.codRestrict S fun x => hr (Algebra.mem_top)
  let b := AlgEquiv.ofInjective ψ.toIntAlgHom hψ
  let φ := (b.symm.toAlgHom.comp f').toRingHom
  have he : ψ.comp φ = f := RingHom.ext fun x => congrArg Subtype.val (b.apply_symm_apply (f' x))
  have hs : g.map φ = p := by
    apply Polynomial.map_injective ψ hψ
    rw [Polynomial.map_map, he, hp]
  exact ⟨φ, hs, fun _ h' => ext_of_map_factor_eq α T g hg (h'.trans hs.symm)⟩

set_option synthInstance.maxHeartbeats 100000 in
include hg in
/-- Evaluation at one pair is injective by the adjacent-field degree. The
neighboring embedding then gives the unique substitution homomorphism. -/
theorem existsUnique_neighborSubstitution [Fintype ι] [DecidableEq ι]
    [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (hh : h.map (algebraMap (coefficientRing α T) E) = subsetPoly α Tᶜ)
    (ρ : (E ≃ₐ[ℚ] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[ℚ] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
    {i l : ι} (hi : i ∈ T) (hl : l ∉ T) :
    ∃! φ : coefficientRing α T →+* TwoRoot.Quotient g h, g.map φ = TwoRoot.replacement g h := by
  let R := coefficientRing α T
  let K := subsetField ℚ α T
  have hr : Function.Injective (algebraMap R E) := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hmg : g.Monic := monic_of_injective hr (hg.symm ▸ subsetPoly_monic α T)
  have hmh : h.Monic := monic_of_injective hr (hh.symm ▸ subsetPoly_monic α Tᶜ)
  have ha : aeval (α i) g = 0 := by
    rw [← eval_map_algebraMap, hg, eval_subsetPoly_eq_zero_iff hinj]
    exact hi
  have hb : aeval (α l) h = 0 := by
    rw [← eval_map_algebraMap, hh, eval_subsetPoly_eq_zero_iff hinj, Finset.mem_compl]
    exact hl
  let ψ := TwoRoot.eval ha hb
  have hψ : Function.Injective ψ := by
    apply TwoRoot.eval_injective ha hb hmg hmh K (fun _ _ he => Subtype.ext he)
    rw [finrank_adjoin_eq_compositumDegree, ← natDegree_map_eq_of_injective hr,
      ← natDegree_map_eq_of_injective hr h, hg, hh, natDegree_subsetPoly, natDegree_subsetPoly,
      Finset.card_compl, ← Nat.card_eq_fintype_card]
    exact (relfinrank_neighbor ρ hact hinj hfull hi hl).2.1
  let j := AlgHom.id ℚ E
  obtain ⟨e, he⟩ := embeddings_by_subset ρ hact hinj hfull T j
  let U : Set.powersetCard ι T.card := ⟨insert l (T.erase i), neighbor_card hi hl⟩
  let f := (e U).toRingHom.comp (algebraMap R K)
  apply lift_factor_map α T g hg f ψ.toRingHom hψ
  have hw : g.map (ψ.toRingHom.comp (algebraMap R (TwoRoot.Quotient g h))) =
      (subsetPoly α T).map j.toRingHom := by
    rw [show ψ.toRingHom.comp (algebraMap R (TwoRoot.Quotient g h)) = algebraMap R E from
      RingHom.ext ψ.commutes, hg]
    exact Polynomial.map_id.symm
  exact (map_replacement g h α T hi hl j ψ.toRingHom hw
    (TwoRoot.eval_left ha hb) (TwoRoot.eval_right ha hb)).trans
      (map_factor_of_coeffIn α T g hg j U.val (e U) (he U).1).symm

end RootSubsetFields

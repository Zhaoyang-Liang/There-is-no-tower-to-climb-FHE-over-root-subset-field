import Artifact.Support.LinearAlgebra.SchurSpan
import Artifact.Support.LinearAlgebra.MonomialSymmetric
import Artifact.Support.LinearAlgebra.BasisLift
import Artifact.Support.RootSubsetFields.Elementary

/-! # Integral bases of a root subset coefficient ring -/

noncomputable section

namespace RootSubsetFields

open Polynomial RSFBase

/-- For a root subset of a monic integer polynomial, the expected field degree
makes both rectangular families integral bases of the coefficient ring. -/
theorem integralBases {ι E : Type*} [Field E] [CharZero E] {k m : ℕ} (h : k ≤ m)
    (p : ℤ[X]) (hp : p.Monic) (hm : p.natDegree = m)
    (α : ι → E) (hinj : Function.Injective α) (hx : ∀ i, aeval (α i) p = 0)
    (T : Finset ι) (t : Fin k ↪ ι) (ht : Finset.univ.map t = T)
    (hd : Module.finrank ℚ (subsetField ℚ α T) = m.choose k) :
    ∃ b s : Module.Basis (RectTuple k m) ℤ (coefficientRing α T),
      (∀ a, ((b a).val : E) = monomialSymmValue (fun i => (a i).val) (α ∘ t)) ∧
      (∀ a, ((s a).val : E) = schurValue a (α ∘ t)) := by
  let K := subsetField ℚ α T
  let A := coefficientRing α T
  let iK := K.val.toRingHom.toIntAlgHom
  let f := (iK.comp A.val).toLinearMap
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hfr : f.range = (A.map iK).toSubmodule := by
    change (iK.comp A.val).range.toSubmodule = _
    rw [AlgHom.range_comp, Subalgebra.range_val]
  let x := α ∘ t
  have hcard : T.card = k := by
    rw [← ht, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hs : A.map iK =
      Algebra.adjoin ℤ ((fun j => (Finset.univ.val.map x).esymm j) '' Set.Icc 1 k) := by
    unfold A
    rw [coefficientRing_eq_adjoin_esymm, AlgHom.map_adjoin, Set.image_image]
    change Algebra.adjoin ℤ (subsetESymm α T '' Set.Icc 1 T.card) = _
    rw [hcard, ← ht]
    unfold subsetESymm
    rw [Finset.map_val, Multiset.map_map]
  have hx' : Function.Injective x := hinj.comp t.injective
  have hr : f.range = Submodule.span ℤ (Set.range (fun a : RectTuple k m => schurValue a x)) := by
    rw [hfr, hs]
    exact esymm_adjoin_Icc_eq_schurSpan h p hp hm x (fun i => hx (t i)) hx'
  have hr' : f.range = Submodule.span ℤ (Set.range (fun a : RectTuple k m =>
      monomialSymmValue (fun i => (a i).val) x)) :=
    hr.trans (span_monomialSymmValue_eq_span_schurValue h hx').symm
  let _ : IsFractionRing A K := coefficientRing_fraction α T
  have hc : Nat.card (RectTuple k m) = Module.finrank ℤ A :=
    (card_rectTuple h).trans (hd.symm.trans (IsFractionRing.finrank_eq ℤ ℚ A K))
  let _ : Finite (RectTuple k m) := Finite.of_equiv _ (tupleSubsetEquiv h).symm
  obtain ⟨b, hb⟩ := exists_basis_of_span_range f hf _ hr' hc
  obtain ⟨s, hs⟩ := exists_basis_of_span_range f hf _ hr hc
  exact ⟨b, s, hb, hs⟩

end RootSubsetFields

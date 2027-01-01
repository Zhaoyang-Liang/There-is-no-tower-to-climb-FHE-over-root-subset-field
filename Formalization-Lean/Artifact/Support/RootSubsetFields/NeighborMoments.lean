import Artifact.Support.RootSubsetFields.FullNeighborTrace

/-! # Coefficients of a single-root substitution in the two-root power basis -/

noncomputable section
namespace RSFBase.TwoRoot
open Polynomial

variable {R K : Type*} [CommRing R] [CommRing K] {g h : R[X]}

/-- A ring homomorphism evaluates the power-basis expansion term by term. -/
theorem map_eq_sum_basis (hg : g.Monic) (hh : h.Monic)
    (w : Quotient g h →+* K) (z : Quotient g h) :
    w z = ∑ b : Fin g.natDegree × Fin h.natDegree,
      w (generator g h false) ^ b.1.val * w (generator g h true) ^ b.2.val *
        w (algebraMap R (Quotient g h) ((basis hg hh).repr z b)) := by
  have he := congrArg w ((basis hg hh).sum_repr z).symm
  rw [map_sum] at he
  refine he.trans (Finset.sum_congr rfl fun b _ => ?_)
  have hb : basis hg hh b =
      generator g h false ^ b.1.val * generator g h true ^ b.2.val := by
    obtain ⟨a, c⟩ := b
    rw [basis_apply]
    simp [generator, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]
  rw [Algebra.smul_def, hb, map_mul, map_mul, map_pow, map_pow, mul_comm]

end RSFBase.TwoRoot

namespace RootSubsetFields
open Set Polynomial RSFBase

variable {I E L : Type*} [Fintype I] [DecidableEq I]
    [Field E] [CharZero E] [Field L] [CharZero L]

/-- One exponent for the removed root, one for the newly inserted root. -/
abbrev NeighborExponents (T : Finset I) := Fin T.card × Fin (Nat.card I - T.card)

/-- The same coefficient maps reconstruct all directed neighbors at every embedding. -/
def NeighborMomentFormula (α : I → E) (T : Finset I) (j : E →ₐ[ℚ] L)
    (e : powersetCard I T.card → (subsetField ℚ α T →ₐ[ℚ] L))
    (F : NeighborExponents T → (coefficientRing α T →+ coefficientRing α T)) : Prop :=
  ∀ (x : coefficientRing α T) (U V : powersetCard I T.card) (i l : I),
    i ∈ U.val → l ∉ U.val → V.val = insert l (U.val.erase i) →
      e V x.val = ∑ b, j (α i) ^ b.1.val * j (α l) ^ b.2.val * e U (F b x).val

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Taking coordinates of the substitution in the product power basis yields
additive coefficient maps with the precise exponent ranges of the two factors. -/
theorem HasNeighborTrace.exists_neighborMoments
    {α : I → E} {T : Finset I} {f : ℤ[X]} {j : E →ₐ[ℚ] L}
    (htrace : HasNeighborTrace α T f j) :
    ∃ e : powersetCard I T.card ≃ (subsetField ℚ α T →ₐ[ℚ] L),
      (∀ U n, e U (coeffIn ℚ α T n) = j ((subsetPoly α U.val).coeff n)) ∧
      ∃ F : NeighborExponents T → (coefficientRing α T →+ coefficientRing α T),
        NeighborMomentFormula α T j e F := by
  obtain ⟨g, h, _, _, hmg, hmh, hdg, hdh, _, _, e, he, φ, _, _, hw⟩ := htrace
  let σ : NeighborExponents T ≃ Fin g.natDegree × Fin h.natDegree :=
    Equiv.prodCongr (finCongr hdg.symm) (finCongr hdh.symm)
  let F : NeighborExponents T → (coefficientRing α T →+ coefficientRing α T) := fun b =>
    ((TwoRoot.basis hmg hmh).coord (σ b)).toAddMonoidHom.comp φ.toAddMonoidHom
  refine ⟨e, he, F, ?_⟩
  intro x U V i l hi hl hV
  let p : NeighborPair U := (⟨i, hi⟩, ⟨l, Finset.mem_compl.mpr hl⟩)
  have hv : V = neighborSubset U p := Subtype.ext hV
  obtain ⟨w, hw', h₀, h₁, hsub, _⟩ := hw U
  rw [hv, ← hsub p x, TwoRoot.map_eq_sum_basis hmg hmh, ← σ.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h₀, h₁, hw']
  rfl

end RootSubsetFields

import Artifact.Article.Carry.CarryPhase
import Artifact.Article.Noise.UniformRescale
import Artifact.Support.NoiseAnalysis.GridProduct
import Artifact.Support.HomomorphicEncryption.DigitTranslation

/-! # Uniformity in the actual quotient ring and in centered coefficient coordinates -/

noncomputable section
namespace RSF.Carry
open Module RSFBase RSFBase.HomomorphicEncryption RSFBase.NoiseAnalysis
open MeasureTheory ProbabilityTheory

variable {R I Ω : Type*} [CommRing R] [Fintype I] [DecidableEq I] {q : ℕ}

def indexClass (q : ℕ) [NeZero q] : ZMod q ≃ Fin q :=
  (Equiv.addRight (↑(q/2) : ZMod q)).trans
    { toFun := fun z => ⟨z.val, z.val_lt⟩
      invFun := fun i => i.val
      left_inv := fun z => ZMod.natCast_zmod_val z
      right_inv := fun i => by
        apply Fin.ext
        exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt i.isLt) }

theorem indexClass_spec [NeZero q] (z : ℤ) :
    ((indexClass q z).val : ℤ) - (↑(q/2) : ℤ) ≡ z [ZMOD (q:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  change (↑((z:ZMod q) + ↑(q/2)).val : ZMod q) - ↑(q/2) = z
  rw [ZMod.natCast_zmod_val, add_sub_cancel_right]

def basisIndices (B : Basis I ℤ R) (q : ℕ) [NeZero q] :
    (R ⧸ Ideal.span {(q : R)}) ≃ (I → Fin q) := by
  letI := quotientModAlgebra q R
  exact (quotientBasis q B).equivFun.toEquiv.trans (Equiv.piCongrRight fun _ => indexClass q)

omit [DecidableEq I] in
theorem normalized_basisIndices (B : Basis I ℤ R) [NeZero q] (hq : Odd q) {x : R}
    (hx : BasisCentered B q x) (i : I) :
    normalized B q x i = RSFBase.midpoint
      (basisIndices B q (Ideal.Quotient.mk (Ideal.span {(q:R)}) x) i) := by
  let _ := quotientModAlgebra q R
  change (B.repr x i:ℝ)/q = RSFBase.midpoint (indexClass q
    ((quotientBasis q B).repr (Ideal.Quotient.mk _ x) i))
  rw [quotientBasis_repr, ← normalized_class hq (indexClass_spec (q := q) (B.repr x i)),
    centered_eq_self hq (hx i)]

theorem uniform_equiv {A D : Type*} [Fintype A] [Fintype D] [Nonempty A] [Nonempty D]
    (e : A ≃ D) : (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype D := by
  classical
  apply PMF.ext
  intro y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro x hx
    exact ite_eq_right (fun h => hx (e.injective (h.symm.trans (e.apply_symm_apply y).symm)))

theorem uniform_basis [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : Basis I ℤ R) [NeZero q] (hq : Odd q) (x : Ω → R)
    (hx : ∀ ω, BasisCentered B q (x ω))
    (hy : MeasurePreserving
      (fun ω => basisIndices B q (Ideal.Quotient.mk (Ideal.span {(q:R)}) (x ω)))
      μ (PMF.uniformOfFintype _).toMeasure) :
    iIndepFun (fun i ω => normalized B q (x ω) i) μ ∧
      ∀ i, GridLaw μ q (fun ω => normalized B q (x ω) i) := by
  simp_rw [normalized_basisIndices B hq (hx _)]
  exact uniform_vector hy

theorem pmf_uniform_basis [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (B : Basis I ℤ R) (hq : Odd q) (x : Ω → R) (hx : ∀ ω, BasisCentered B q (x ω))
    (p : PMF Ω) :
    let _ := residueFintype B hq.pos
    p.map (fun ω => Ideal.Quotient.mk (Ideal.span {(q:R)}) (x ω)) = PMF.uniformOfFintype _ →
    iIndepFun (fun i ω => normalized B q (x ω) i) p.toMeasure ∧
      ∀ i, GridLaw p.toMeasure q (fun ω => normalized B q (x ω) i) := by
  intro inst hu
  let _ : NeZero q := ⟨hq.pos.ne'⟩
  let π := fun ω => Ideal.Quotient.mk (Ideal.span {(q:R)}) (x ω)
  apply uniform_basis B hq x hx
  have hm : Measurable (basisIndices B q ∘ π) := measurable_of_countable _
  exact ⟨hm, by
    change Measure.map (basisIndices B q ∘ π) p.toMeasure = _
    rw [PMF.toMeasure_map _ p hm, ← PMF.map_comp, show p.map π = _ from hu, uniform_equiv]⟩

end RSF.Carry

import Artifact.Support.NumberTheory.Order
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Adjoin.FG

/-! # Extending an order by finitely many integral field generators -/

namespace RSFBase

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    (R : Subalgebra ℤ K) [IsFractionRing R K] {s : Set L}

/-- If s generates L over the fraction field of R, the R-algebra it generates
has L as its fraction field. -/
theorem adjoin_fractionRing_of_generates (hs : IntermediateField.adjoin K s = ⊤) :
    IsFractionRing ((Algebra.adjoin R s).restrictScalars ℤ) L := by
  let A := (Algebra.adjoin R s).restrictScalars ℤ
  have hle : (IntermediateField.adjoin K s).toSubfield ≤ Subfield.closure (A : Set L) := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    apply Set.union_subset
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R x
      rw [map_div₀, ← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R K L]
      exact Subfield.div_mem _ (Subfield.subset_closure ((Algebra.adjoin R s).algebraMap_mem a))
        (Subfield.subset_closure ((Algebra.adjoin R s).algebraMap_mem b))
    · exact fun _ hz => Subfield.subset_closure (Algebra.subset_adjoin (R := R) hz)
  rw [hs, IntermediateField.top_toSubfield] at hle
  have hm : Subring.closure (A : Set L) ≤ A.toSubring := Subring.closure_le.mpr le_rfl
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.mp (hle (show z ∈ (⊤ : Subfield L) from trivial))
  exact ⟨⟨a, hm ha⟩, ⟨b, hm hb⟩, e.symm⟩

/-- Adjoining a finite set of integral generators to an order gives an order
of full absolute rank in the generated number field. -/
theorem isOrderIn_adjoin_of_generates [NumberField L] [Module.Finite ℤ R]
    (hs : IntermediateField.adjoin K s = ⊤) (hf : s.Finite) (hi : ∀ z ∈ s, IsIntegral R z) :
    let A := (Algebra.adjoin R s).restrictScalars ℤ
    IsOrderIn A ∧ Module.finrank ℤ A = Module.finrank ℚ L := by
  intro A
  let _ : IsFractionRing A L := adjoin_fractionRing_of_generates R hs
  let _ : Module.Finite R (Algebra.adjoin R s) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral hf hi
  let hT : IsScalarTower ℤ R (Algebra.adjoin R s) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let _ : Module.Finite ℤ A :=
    @Module.Finite.trans ℤ R (Algebra.adjoin R s) _ _ _ _ _ _ hT _ _
  exact ⟨isOrderIn_of_finite_of_fractionRing A, (IsFractionRing.finrank_eq ℤ ℚ A L).symm⟩

end RSFBase

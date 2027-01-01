import Artifact.Support.RootSubsetFields.Structure
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.Trace.Basic

/-! # Intersections of root-subset fields and the obstruction to CM embeddings -/

noncomputable section
open IntermediateField NumberField
open scoped ComplexConjugate

namespace RSFBase

/-- Every complex image of a subfield of a CM field is closed under conjugation.
The relative trace of the CM conjugate computes the conjugate in the subfield
after division by the relative degree. -/
theorem conj_mem_fieldRange_of_cm_embedding {K L : Type*} [Field K] [CharZero K]
    [Field L] [NumberField L] [IsCMField L] (e : K →ₐ[ℚ] L) (j : K →ₐ[ℚ] ℂ) (x : K) :
    conj (j x) ∈ j.fieldRange := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  let _ : Algebra K ℂ := j.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun r => (e.commutes r).symm)
  let _ : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let y := IsCMField.complexConj L (e x)
  have he (σ : L →ₐ[K] ℂ) : σ y = conj (j x) :=
    (IsCMField.complexEmbedding_complexConj L σ.toRingHom (e x)).trans
      (congrArg (starRingEnd ℂ) (σ.commutes x))
  have ht : j (Algebra.trace K L y) = (Module.finrank K L : ℂ) * conj (j x) := by
    change algebraMap K ℂ (Algebra.trace K L y) = _
    rw [trace_eq_sum_embeddings ℂ]
    simp only [he, Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
  have hn : (Module.finrank K L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  apply AlgHom.mem_fieldRange.mpr
  refine ⟨Algebra.trace K L y / Module.finrank K L, ?_⟩
  rw [map_div₀, map_natCast, ht, mul_div_cancel_left₀ _ hn]

/-- A complex image of a field admitting an embedding in a CM field is stable
under the rational algebra endomorphism induced by conjugation. -/
theorem fieldRange_conj_eq_of_cm_embedding {K L : Type*} [Field K] [CharZero K]
    [Field L] [NumberField L] [IsCMField L] (e : K →ₐ[ℚ] L) (j : K →ₐ[ℚ] ℂ) :
    j.fieldRange.map (starRingEnd ℂ).toRatAlgHom = j.fieldRange := by
  ext z
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact conj_mem_fieldRange_of_cm_embedding e j y
  · intro hz
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hz
    exact ⟨conj (j x), conj_mem_fieldRange_of_cm_embedding e j x, star_star _⟩

/-- Real elements of a field lie in its intersection with its conjugate. -/
theorem inf_real_eq_bot_of_inf_conj_eq_bot (K : IntermediateField ℚ ℂ)
    (h : K ⊓ K.map (starRingEnd ℂ).toRatAlgHom = ⊥) :
    K ⊓ Complex.ofRealHom.toRatAlgHom.fieldRange = ⊥ := by
  apply bot_unique
  rw [← h]
  refine le_inf inf_le_left ?_
  intro x hx
  obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.mp hx.2
  exact IntermediateField.mem_map _ |>.mpr ⟨x, hx.1, Complex.conj_eq_iff_real.mpr ⟨r, hr.symm⟩⟩

end RSFBase

namespace RootSubsetFields

section

variable {ι F E : Type*} [Finite ι] [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    {α : ι → E} (ρ : (E ≃ₐ[F] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[F] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
include hact hinj hfull

/-- Distinct subsets of the same size strictly below half generate fields
whose intersection is the base field. -/
theorem subsetField_inf_eq_bot {T U : Finset ι} (hc : T.card = U.card)
    (hsmall : 2 * T.card < Nat.card ι) (hne : T ≠ U) :
    subsetField F α T ⊓ subsetField F α U = ⊥ := by
  have hp : 0 < T.card := by
    by_contra! h
    exact hne ((Finset.card_eq_zero.mp (by omega)).trans (Finset.card_eq_zero.mp (by omega)).symm)
  exact disjoint_iff.mp ((subsetField_isAtom ρ hact hinj hfull T hp hsmall).disjoint_of_ne
    (subsetField_isAtom ρ hact hinj hfull U (by omega) (by omega))
    (fun he => hne (subset_eq_of_field_eq ρ hact hinj hfull hc hsmall he)))

/-- The same intersection after any common embedding. -/
theorem map_subsetField_inf_eq_bot {L : Type*} [Field L] [Algebra F L]
    (j : E →ₐ[F] L) {T U : Finset ι} (hc : T.card = U.card)
    (hsmall : 2 * T.card < Nat.card ι) (hne : T ≠ U) :
    (subsetField F α T).map j ⊓ (subsetField F α U).map j = ⊥ := by
  rw [← IntermediateField.map_inf, subsetField_inf_eq_bot ρ hact hinj hfull hc hsmall hne,
    IntermediateField.map_bot]

end

/-- If the conjugate field corresponds to another equally sized subset and
the subset is smaller than half the roots, the two fields are distinct and
intersect only in the rationals. This also rules out embeddings in CM fields. -/
theorem intersection_with_conjugate {ι E : Type*} [Finite ι] [Field E] [CharZero E]
    [FiniteDimensional ℚ E] [IsGalois ℚ E]
    {α : ι → E} (ρ : (E ≃ₐ[ℚ] E) →* Equiv.Perm ι)
    (hact : ∀ (σ : E ≃ₐ[ℚ] E) i, σ (α i) = α (ρ σ i))
    (hinj : Function.Injective α) (hfull : Function.Surjective ρ)
    (j : E →ₐ[ℚ] ℂ) {T U : Finset ι} (hc : T.card = U.card)
    (hsmall : 2 * T.card < Nat.card ι) (hne : T ≠ U)
    (hconj : ((subsetField ℚ α T).map j).map (starRingEnd ℂ).toRatAlgHom =
      (subsetField ℚ α U).map j) :
    let K := (subsetField ℚ α T).map j
    K ≠ K.map (starRingEnd ℂ).toRatAlgHom ∧
    K ⊓ K.map (starRingEnd ℂ).toRatAlgHom = ⊥ ∧
    K ⊓ Complex.ofRealHom.toRatAlgHom.fieldRange = ⊥ ∧
    ∀ (L : Type*) [Field L] [NumberField L] [IsCMField L], IsEmpty (subsetField ℚ α T →ₐ[ℚ] L) := by
  intro K
  have hn : K ≠ K.map (starRingEnd ℂ).toRatAlgHom := by
    intro he
    have hf := IntermediateField.map_injective j (he.trans hconj)
    exact hne (subset_eq_of_field_eq ρ hact hinj hfull hc hsmall hf)
  have hi : K ⊓ K.map (starRingEnd ℂ).toRatAlgHom = ⊥ := by
    unfold K
    rw [hconj]
    exact map_subsetField_inf_eq_bot ρ hact hinj hfull j hc hsmall hne
  refine ⟨hn, hi, RSFBase.inf_real_eq_bot_of_inf_conj_eq_bot K hi, fun L _ _ _ => ⟨fun e => hn ?_⟩⟩
  have he := RSFBase.fieldRange_conj_eq_of_cm_embedding e (j.comp (subsetField ℚ α T).val)
  unfold K
  rw [← IntermediateField.fieldRange_comp_val]
  exact he.symm

end RootSubsetFields

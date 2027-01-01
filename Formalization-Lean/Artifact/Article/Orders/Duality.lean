import Artifact.Article.Orders.Resultant
import Artifact.Article.Bases.SchurTrace
import Artifact.Support.NumberTheory.TraceDualEmbeddings

/-! # The principal trace dual, Euclidean dual and the inverse of the embedding matrix -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Module Set
open scoped Pointwise ComplexConjugate

variable {m : ℕ} (hm : 2 ≤ m) (hev : Even m) (T : Finset (Roots (trinomial m)))

include hm hev in
/-- The residue identity on Schur coordinates gives integrality of the trace. -/
theorem trace_div_resultant (x : coefficientRing (root (trinomial m)) T) :
    ∃ n : ℤ, algebraMap ℤ ℚ n =
      Algebra.trace ℚ (rootField (trinomial m) T) (x.val / (trinomialResultant m T).val) := by
  classical
  let p := trinomial m
  obtain ⟨t, ht⟩ := exists_fin_enumeration T
  let g : Fin m ≃ Roots p := (Finite.equivFinOfCardEq (root_count hm)).symm
  let j : p.SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have h : T.card ≤ m := (Finset.card_le_univ T).trans_eq
    (Nat.card_eq_fintype_card.symm.trans (root_count hm))
  obtain ⟨_, s, e, _, _, _, hS, he, _⟩ := trinomial_evaluationByMinors hm hev h T t ht g j
  have hv : Function.Injective (j ∘ root p ∘ g) :=
    j.injective.comp ((distinct p).comp g.injective)
  exact trace_div_of_schurMatrix h hv (s.reindex (tupleSubsetEquiv h)) e hS
    (trinomialResultant m T).val (fun U =>
      eval_subsetResultant_of_selected _ T (intTrinomial_all_roots hm) t ht g j U (e U) (he U)) x

include hm hev in
/-- The denominator of the dual is the actual resultant of the complementary factors. -/
theorem traceDual (hk : 1 ≤ T.card) :
    let A := coefficientRing (root (trinomial m)) T
    let K := rootField (trinomial m) T
    let ρ := (trinomialResultant m T).val
    orderTraceDual A = ρ⁻¹ • (A : Set K) ∧
    ∀ {τ : Type} [Fintype τ] (e : τ ≃ (K →ₐ[ℚ] ℂ)),
      orderEuclideanDual e A = (fun (y : K) t => conj (e t y)) '' (ρ⁻¹ • (A : Set K)) := by
  classical
  intro A K ρ
  let _ : IsFractionRing A K := coefficientRing_fraction _ _
  obtain ⟨t, ht⟩ := exists_fin_enumeration T
  have h : T.card ≤ m := (Finset.card_le_univ T).trans_eq
    (Nat.card_eq_fintype_card.symm.trans (root_count hm))
  obtain ⟨_, s, _⟩ := integralCoordinates hm hev h T t ht
  let b := s.reindex (tupleSubsetEquiv h)
  have hN : Algebra.norm ℚ ρ = (Algebra.discr ℤ b : ℚ) ∨
      Algebra.norm ℚ ρ = -(Algebra.discr ℤ b : ℚ) := by
    unfold ρ
    rw [trinomialResultant_norm hm hev T hk, coefficientRing_discr hm hev T hk b]
    rcases neg_one_pow_eq_or ℤ (m.choose 2 * (m - 2).choose (T.card - 1)) with he | he <;>
      simp [he]
  have hρ : ρ ≠ 0 := fun hz => trinomialResultant_ne_zero hm T (Subtype.ext hz)
  have htr := trace_div_resultant hm hev T
  exact ⟨orderTraceDual_eq_inv_smul A b ρ hρ htr hN, fun e =>
    orderEuclideanDual_eq_conj_inv_smul e A b ρ hρ htr hN⟩

end RSF

import Artifact.Support.Combinatorics.Enumeration
import Artifact.Support.NumberTheory.OrderDiscriminant
import Artifact.Article.Orders.SchurDiscriminant
import Artifact.Article.Bases.IntegralEvaluation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Discriminant of the coefficient order -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Module

/-- The order discriminant formula holds for any finite integral basis, in
particular for both bases of the integral coordinates lemma. -/
theorem coefficientRing_discr {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card)
    {I : Type*} [Fintype I] [DecidableEq I]
    (b : Basis I ℤ (coefficientRing (root (trinomial m)) T)) :
    Algebra.discr ℤ b = (intTrinomial m).discr ^ (m - 2).choose (T.card - 1) := by
  classical
  let p := trinomial m
  obtain ⟨t, ht⟩ := exists_fin_enumeration T
  let g : Fin m ≃ Roots p := (Finite.equivFinOfCardEq (root_count hm)).symm
  let j : p.SplittingField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have h : T.card ≤ m := by
    calc
      _ ≤ Fintype.card (Roots p) := Finset.card_le_univ T
      _ = m := Nat.card_eq_fintype_card.symm.trans (root_count hm)
  obtain ⟨_, s, e, _, _, _, hS, _⟩ := trinomial_evaluationByMinors hm hev h T t ht g j
  let _ : IsFractionRing (coefficientRing (root p) T) (rootField p T) :=
    coefficientRing_fraction _ _
  have hd := order_discr_eq_sq_det (coefficientRing (root p) T)
    (s.reindex (tupleSubsetEquiv h)) e
  rw [hS, det_schurMatrix_sq_eq_discr hm hk h g j] at hd
  exact (int_discr_eq_of_basis b (s.reindex (tupleSubsetEquiv h))).trans
    ((FaithfulSMul.algebraMap_injective ℤ ℂ) hd)

end RSF

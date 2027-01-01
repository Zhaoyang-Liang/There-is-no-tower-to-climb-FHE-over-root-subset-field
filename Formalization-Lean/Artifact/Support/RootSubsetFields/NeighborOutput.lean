import Artifact.Support.HomomorphicEncryption.TraceEvaluation
import Artifact.Support.RootSubsetFields.FullNeighborTrace

/-! # The exact trace output formula in a root-subset coefficient order -/

noncomputable section
namespace RootSubsetFields
open Set Module Polynomial RSFBase RSFBase.HomomorphicEncryption

variable {I ι κ E : Type*} [Fintype I] [DecidableEq I] [Fintype ι] [Finite κ]
  [Field E] [CharZero E]

theorem neighborSubset_ne {k : ℕ} (U : powersetCard I k) (p : NeighborPair U) :
    neighborSubset U p ≠ U := by
  intro he
  have h : p.2.val ∈ (neighborSubset U p).val := Finset.mem_insert_self _ _
  rw [he] at h
  exact (Finset.mem_compl.mp p.2.property) h

omit [Fintype ι] in
/-- The stacked matrix has the stated diagonal and one entry at each distinct neighbor.
Every other entry is zero. -/
theorem neighborTraceMatrix_entries {R K B : Type*} [CommRing R] [Field K] [Algebra R K]
    [CommRing B] {k : ℕ} (ev : powersetCard I k → K →+* ℂ)
    (grid : ∀ U : powersetCard I k, NeighborPair U → (B →+* ℂ))
    (d : ι → R) (w : ι → B) (scale : ι → ℝ) (U : powersetCard I k) (l : ι) :
    let M := normalizedTraceMatrix ev neighborSubset grid d w scale
    M U (l,U) = ev U (algebraMap R K (d l)) / (scale l : ℂ) ∧
    (∀ p : NeighborPair U, M U (l,neighborSubset U p) = grid U p (w l) / (scale l : ℂ)) ∧
    (∀ V, U ≠ V → (∀ p, neighborSubset U p ≠ V) → M U (l,V) = 0) :=
  ⟨normalizedTraceMatrix_diag _ _ _ _ _ _ _ (neighborSubset_ne U) _,
   normalizedTraceMatrix_neighbor _ _ _ _ _ _ _ (neighborSubset_ne U) (neighborSubset_injective U) _,
   fun _ h hin => normalizedTraceMatrix_zero _ _ _ _ _ _ _ _ h hin _⟩

set_option synthInstance.maxHeartbeats 140000 in
/-- The statement includes the concrete two-root algebra, its power basis,
the substitution, and the same evaluations used for the matrix and the lifts. -/
def NeighborTraceFormula (α : I → E) (T : Finset I) (f : ℤ[X]) (j : E →ₐ[ℚ] ℂ)
    (b : Basis κ ℤ (coefficientRing α T)) (Δ : ι → ℝ) : Prop :=
  let R := coefficientRing α T
  let K := subsetField ℚ α T
  letI : IsFractionRing R K := coefficientRing_fraction α T
  ∃ (g h : R[X]) (hg : g.Monic) (hh : h.Monic),
    g.map (algebraMap R E) = subsetPoly α T ∧ h.map (algebraMap R E) = subsetPoly α Tᶜ ∧
    g.natDegree = T.card ∧ h.natDegree = Nat.card I - T.card ∧
    h = f.map (algebraMap ℤ R) /ₘ g ∧ g * h = f.map (algebraMap ℤ R) ∧
    ∃ (e : powersetCard I T.card ≃ (K →ₐ[ℚ] ℂ)) (σ : R →+* TwoRoot.Quotient g h)
      (grid : ∀ U : powersetCard I T.card, NeighborPair U → (TwoRoot.Quotient g h →+* ℂ)),
      (∀ U n, e U (coeffIn ℚ α T n) = j ((subsetPoly α U.val).coeff n)) ∧
      g.map σ = TwoRoot.replacement g h ∧
      (∀ U p (r : R), grid U p (algebraMap R (TwoRoot.Quotient g h) r) = e U r.val) ∧
      (∀ U p, grid U p (TwoRoot.generator g h false) = j (α p.1)) ∧
      (∀ U p, grid U p (TwoRoot.generator g h true) = j (α p.2)) ∧
      (∀ U p x, grid U p (σ x) = e (neighborSubset U p) x.val) ∧
      TraceEvaluation (fun U => (e U).toRingHom) neighborSubset grid σ
        (Algebra.trace R (TwoRoot.Quotient g h)) ∧
      TraceOutputFormula b σ (Algebra.trace R (TwoRoot.Quotient g h)) (TwoRoot.basis hg hh)
        (fun U => (e U).toRingHom) neighborSubset grid Δ

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The root substitution and trace theorem supplies all hypotheses of
the public algorithm's output formula at arbitrary positive input scales. -/
theorem HasNeighborTrace.output_formula {α : I → E} {T : Finset I} {f : ℤ[X]} {j : E →ₐ[ℚ] ℂ}
    (ht : HasNeighborTrace α T f j) (b : Basis κ ℤ (coefficientRing α T))
    (Δ : ι → ℝ) (hΔ : ∀ l, 0 < Δ l) : NeighborTraceFormula α T f j b Δ := by
  let R := coefficientRing α T
  let K := subsetField ℚ α T
  let _ : IsFractionRing R K := coefficientRing_fraction α T
  obtain ⟨g, h, hg, hh, hmg, hmh, hdg, hdh, hq, hm, e, he, σ, hσ, _, hw⟩ := ht
  choose grid hgrid using hw
  let ev := fun U => (e U).toRingHom
  let tr := Algebra.trace R (TwoRoot.Quotient g h)
  have htr : TraceEvaluation ev neighborSubset grid σ tr := fun U => (hgrid U).2.2.2.2
  exact ⟨g, h, hmg, hmh, hg, hh, hdg, hdh, hq, hm, e, σ, grid, he, hσ, (fun U => (hgrid U).1),
    (fun U => (hgrid U).2.1), (fun U => (hgrid U).2.2.1), (fun U => (hgrid U).2.2.2.1),
    htr, traceOutput_formula b σ tr (TwoRoot.basis hmg hmh) ev neighborSubset grid htr Δ hΔ⟩

end RootSubsetFields

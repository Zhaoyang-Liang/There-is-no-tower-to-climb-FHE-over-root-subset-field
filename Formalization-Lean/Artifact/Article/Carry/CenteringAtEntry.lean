import Artifact.Support.HomomorphicEncryption.EntryPhase
import Artifact.Article.Encoding.TripleBounds

/-! # Centering at entry in the monomial and Schur bases -/

noncomputable section
namespace RSF
open RSFBase RSFBase.HomomorphicEncryption RootSubsetFields Matrix Set Module
open scoped ComplexConjugate

variable {m k : ℕ}

/-- For the two integral bases of the coefficient order, the overflow is integral
in Schur coordinates. The first row bound recovers the chosen phase lift.
The second row bound places the normalized Schur coordinates in the sine interval. -/
theorem trinomial_centering_at_entry (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (T : Finset (Roots (trinomial m))) (a : Fin k ↪ Roots (trinomial m))
    (ha : Finset.univ.map a = T) (g : Fin m ≃ Roots (trinomial m))
    (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let f := trinomial m
    let A := coefficientRing (root f) T
    let α := j ∘ root f ∘ g
    let S := schurMatrix h α
    let M := monomialMatrix h α
    ∃ (B C : Basis (powersetCard (Fin m) k) ℤ A)
      (ev : powersetCard (Fin m) k ≃ (rootField f T →ₐ[ℚ] ℂ)),
      let R := C.toMatrix B
      (Matrix.of fun U i => ev U (B i).val) = M ∧
      (Matrix.of fun U i => ev U (C i).val) = S ∧
      M = S * R.map (algebraMap ℤ ℂ) ∧
      ∀ q : ℕ, Odd q → ∀ (s : A) (c : A × A),
        let v := decrypt B q s c
        let x := normalizedPhase R q (B.repr v)
        let L := Algebra.leftMulMatrix B s
        (∃ u : A, phase s c = v + (q : A) * u ∧
          normalizedPhase R q ((B.repr c.1 : _ → ℤ) + L *ᵥ B.repr c.2) =
            x + fun i => (C.repr u i : ℝ)) ∧
        ∀ y : A, (q : A) ∣ phase s c - y →
        ∀ (z e : powersetCard (Fin m) k → ℂ) (p : powersetCard (Fin m) k → ℝ),
          (∀ i, ‖z i‖ ≤ p i) →
          (fun i => (B.repr y i : ℂ) / q) = M⁻¹ *ᵥ z + e →
          inverseRowBound M p + ‖e‖ < 1 / 2 →
          v = y ∧
          (inverseRowBound S p + ‖R.map (algebraMap ℤ ℂ) *ᵥ e‖ ≤ 1 / 8 → ‖x‖ ≤ 1 / 8) := by
  intro f A α S M
  obtain ⟨b, c, ev, _, _, hB, hC, _, _, hR, _⟩ :=
    trinomial_evaluationByMinors hm hev h T a ha g j
  let B := b.reindex (tupleSubsetEquiv h)
  let C := c.reindex (tupleSubsetEquiv h)
  refine ⟨B, C, ev, hB, hC, hR, ?_⟩
  intro q hq s c v x L
  refine ⟨entryPhase_overflow B C hq.pos s c, ?_⟩
  intro y hy z e p hz hlift hm'
  let _ : Nonempty (powersetCard (Fin m) k) := ⟨powersetCard.ofFinEmb k _ (Fin.castLEEmb h)⟩
  have hα : Function.Injective α := j.injective.comp ((distinct f).comp g.injective)
  exact entryPhase_of_bounds B C hq hy hR (isUnit_det_monomialMatrix h hα) hlift
    (norm_inverse_mulVec_le M hz) (norm_inverse_mulVec_le S hz) hm'

/-- When only conjugate-pair representatives are stored, the sharper triple
bounds may be substituted for the two full inverse row bounds. -/
theorem triple_centering_at_entry {A : Type*} [CommRing A] {q : ℕ}
    (h : 3 ≤ m) (hev : Even m) {α : Fin m → ℂ} (hα : Function.Injective α)
    (hc : ∀ i, conj (α i) = α i.rev)
    (B C : Basis (powersetCard (Fin m) 3) ℤ A)
    (hR : monomialMatrix h α = schurMatrix h α * (C.toMatrix B).map (algebraMap ℤ ℂ))
    (hq : Odd q) {s : A} {c : A × A} {y : A} (hy : (q : A) ∣ phase s c - y)
    [Fintype (tripleReps m)] (z e : powersetCard (Fin m) 3 → ℂ)
    (hz : ConjVector (subsetConjugation 3 Fin.revPerm) z)
    (p : tripleReps m → ℝ) (hp : ∀ T : tripleReps m, ‖z T‖ ≤ p T)
    (hlift : (fun i => (B.repr y i : ℂ) / q) = (monomialMatrix h α)⁻¹ *ᵥ z + e)
    (hm : gainLoad (tripleA α (tripleReps m)) p + ‖e‖ < 1 / 2) :
    let R := C.toMatrix B
    let v := decrypt B q s c
    v = y ∧
      (tripleInvRowMax h α *
        Real.sqrt (2 * ∑ T : tripleReps m, ‖schurDelta 3 1 α T‖ ^ 2 * p T ^ 2) +
          ‖R.map (algebraMap ℤ ℂ) *ᵥ e‖ ≤ 1 / 8 →
        ‖normalizedPhase R q (B.repr v)‖ ≤ 1 / 8) :=
  entryPhase_of_bounds B C hq hy hR (isUnit_det_monomialMatrix h hα) hlift
    (triple_monomial_bound h hα hc _ (tripleReps_iff hev) z hz p hp)
    (triple_schur_bound h hα hc _ (tripleReps_iff hev) z hz p hp) hm

end RSF

import Artifact.Support.HomomorphicEncryption.OperationEstimates
import Artifact.Article.Bases.IntegralEvaluation

/-! # Deterministic rounding bounds on the monomial evaluation rows -/

noncomputable section
namespace RSF
open RSFBase RSFBase.HomomorphicEncryption RootSubsetFields Module Set Matrix

variable {m k : ℕ}

/-- The row sums used by the rescaling, key-switching and joint product estimates
are exactly those of the actual monomial matrix. The same basis and embeddings
work simultaneously for all slots, divisors, radix digits and input values. -/
theorem trinomial_slot_rounding_bounds (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (T : Finset (Roots (trinomial m))) (t : Fin k ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T)
    (g : Fin m ≃ Roots (trinomial m)) (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ) :
    let P := trinomial m
    let A := coefficientRing (root P) T
    let K := rootField P T
    let _ : IsFractionRing A K := coefficientRing_fraction _ _
    let φ := algebraMap A K
    let M := monomialMatrix h (j ∘ root P ∘ g)
    ∃ (B : Basis (powersetCard (Fin m) k) ℤ A)
      (ev : powersetCard (Fin m) k ≃ (K →ₐ[ℚ] ℂ)),
      (Matrix.of fun U J => ev U (B J).val) = M ∧
      ∀ U : powersetCard (Fin m) k,
        let f := (ev U).toRingHom
        let σ := f.comp φ
        let ℓT := ∑ J, ‖M U J‖
        let RT := fun s => ℓT * (1 + ‖σ s‖) / 2
        slotRowL1 B σ = ℓT ∧ (∀ s, slotRoundBound B σ s = RT s) ∧
        (∀ x : K, ‖f (roundError φ (basisRound B) x)‖ ≤ ℓT / 2) ∧
        (∀ (s : A) (x : K × K), ‖f (pairError φ (basisRound B) s x)‖ ≤ RT s) ∧
        (∀ p : ℕ, Odd p → ∀ (s : A) (x : A × A),
          ‖f (pairError φ (basisRound B) s (pairDiv φ p x))‖ ≤
            (((p : ℝ) - 1) / p) * RT s) ∧
        ∀ G : ℕ, Odd G → ∀ (L : ℕ) (x : A) (i : Fin (Nat.clog G L)),
          ‖σ (digitVector B G L x i)‖ ≤ ((G : ℝ) - 1) * ℓT / 2 := by
  intro P A K inst φ M
  obtain ⟨b, _, ev, _, _, hB, _⟩ := trinomial_evaluationByMinors hm hev h T t ht g j
  let B := b.reindex (tupleSubsetEquiv h)
  refine ⟨B, ev, hB, ?_⟩
  intro U f σ ℓT RT
  have he : slotRowL1 B σ = ℓT := by
    refine Finset.sum_congr rfl fun J _ => ?_
    exact congrArg norm (congrArg (fun D => D U J) hB)
  have hr (s : A) : slotRoundBound B σ s = RT s := by rw [slotRoundBound, he]
  refine ⟨he, hr, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← he]
    exact norm_eval_roundError B f x
  · intro s x
    rw [← hr]
    exact norm_eval_pairError B f s x
  · intro p hp s x
    rw [← hr]
    exact norm_eval_pairError_div B hp f s x
  · intro G hG L x i
    rw [← he]
    exact norm_eval_digitVector B hG L σ x i

end RSF

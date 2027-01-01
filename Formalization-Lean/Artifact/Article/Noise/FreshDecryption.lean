import Artifact.Article.Bases.IntegralCoordinates
import Artifact.Support.HomomorphicEncryption.FreshPhase

/-! # Fresh decryption in monomial symmetric coordinates -/

namespace RSF
open RootSubsetFields RSFBase RSFBase.HomomorphicEncryption

/-- In the order and the monomial symmetric basis of the paper, the phase
has the stated residue and decrypts without wraparound precisely in the
strict centered interval. -/
theorem freshDecryption {m k : ℕ} (hm : 2 ≤ m) (hev : Even m) (h : k ≤ m)
    (T : Finset (Roots (trinomial m))) (t : Fin k ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T) :
    let _ := Fintype.ofEquiv _ (tupleSubsetEquiv h).symm
    let R := coefficientRing (root (trinomial m)) T
    ∃ b : Module.Basis (RectTuple k m) ℤ R,
      (∀ i, ((b i).val : (trinomial m).SplittingField) =
        monomialSymmValue (fun j => (i j).val) (root (trinomial m) ∘ t)) ∧
      ∀ (L Q : ℕ), Odd L → L ∣ Q → ∀ s a e μ u ξ₀ ξ₁ : R,
        let red := basisReduction b
        let pk := publicKey red Q s a e
        let c := freshCiphertext red L pk μ u ξ₀ ξ₁
        let y := μ + (e * u + ξ₀ + ξ₁ * s)
        (L : R) ∣ phase s c - y ∧
          (decrypt b L s c = y ↔ ‖b.equivFun y‖ < (L : ℝ) / 2) := by
  intro inst R
  obtain ⟨b, _, hb, _⟩ := integralCoordinates hm hev h T t ht
  refine ⟨b, hb, ?_⟩
  intro L Q hL hLQ s a e μ u ξ₀ ξ₁ red pk c y
  have hpk := publicKey_phase red Q s a e
  exact ⟨fresh_phase red hLQ hpk μ u ξ₀ ξ₁, decrypt_fresh_iff b red hL hLQ hpk μ u ξ₀ ξ₁⟩

end RSF

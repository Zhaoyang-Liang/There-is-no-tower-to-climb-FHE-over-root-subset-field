import Artifact.Article.Bootstrap.EvalRecovery
import Artifact.Article.Bootstrap.EvalRecoveryBranches

/-! # Recovery from applying the certified graph to both complete input arrays -/

namespace RSF
open RSFBase Set
open scoped ComplexConjugate Real

/-- Completing the perturbed signed inputs gives exactly the matrix packing
of the original data plus the conjugate completion of its perturbations. -/
theorem triplePackedInputs_perturbed {m : ℕ} {α : Fin m → ℂ} {J : ℝ}
    (hm : 3 ≤ m) (hev : Even m) (hα : Function.Injective α) (hc : ∀ i, conj (α i) = α i.rev)
    (hJ : 0 ≤ J) (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ)
    (ζ : powersetCard (Fin m) 3 → ℂ) :
    let t := fun T => (((x T + h T) / (J + 2) : ℝ) : ℂ) + ζ T
    let c := subsetConjugation 3 (Fin.revPerm : Equiv.Perm (Fin m))
    let pack := fun u : powersetCard (Fin m) 3 → ℂ =>
      conjugateBranches c slotRecoverySign (fun T => (slotRecoverySign T : ℂ) * Complex.I * u T)
    pack t = triplePackedInputs hm α J x h + pack ζ := by
  intro t c pack
  let y := triplePackedInputs hm α J x h
  have hi : Function.Involutive c :=
    subsetConjugation_involutive 3 Fin.revPerm (fun i => Fin.rev_rev i)
  have hy : ConjVector c y.1 ∧ ConjVector c y.2 := by
    unfold y triplePackedInputs
    dsimp only
    exact conjVector_signed (schurDelta_triple_conj hc _) (slotPackingSign_conj m 3)
      (conjVector_mulVec_real _ (conj_schurMatrix hm hc) _)
      (conjVector_mulVec_real _ (conj_schurMatrix hm hc) _) _
  have hz : ConjVector c (pack ζ).1 ∧ ConjVector c (pack ζ).2 :=
    conjVector_conjugateBranches hi slotRecoverySign_cases (slotRecoverySign_conj hev) _
  refine conjugateBranches_eq_of_selected hi slotRecoverySign_cases (slotRecoverySign_conj hev)
    (hy.1.add hz.1) (hy.2.add hz.2) ?_
  intro T
  have hs := triplePackedInputs_selected hm hev hα hc hJ x h T
  have hd := conjugateBranches_selected c slotRecoverySign
    (fun U => (slotRecoverySign U : ℂ) * Complex.I * ζ U) T
  change (if slotRecoverySign T = 1 then (pack ζ).1 T else (pack ζ).2 T) = _ at hd
  simp only [Pi.add_apply, t, mul_add]
  rw [← hs, ← hd]
  split <;> rfl

/-- Apply any conjugation-preserving evaluator on the two complete arrays.
The margin of the approximation rectangle is arbitrary. -/
theorem evalRecovery_arrays {m : ℕ} {α : Fin m → ℂ}
    {F : ℂ → ℂ} {J E η ηmax : ℝ} (hJ : 0 ≤ J) (hconj : ∀ z, conj (F z) = F (conj z))
    (hF : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → EvalRectangleBound F J ε E ηmax)
    (hm : 3 ≤ m) (hev : Even m) (hα : Function.Injective α) (hc : ∀ i, conj (α i) = α i.rev)
    (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ)
    (ζ : powersetCard (Fin m) 3 → ℂ) (hx : ∀ T, |x T| ≤ 1 / 8)
    (hh : ∀ T, |(h T : ℝ)| ≤ J) (hζ : ∀ T, ‖ζ T‖ ≤ η) (hη : η ≤ ηmax) :
    let c := subsetConjugation 3 (Fin.revPerm : Equiv.Perm (Fin m))
    let y := triplePackedInputs hm α J x h +
      conjugateBranches c slotRecoverySign (fun T => (slotRecoverySign T : ℂ) * Complex.I * ζ T)
    let v := unpackSlotBranches hm α (fun T => F (y.1 T) ^ 64 - 1)
      (fun T => F (y.2 T) ^ 64 - 1)
    let ω₀ := 2 * π * (J + 2)
    ∀ T, |v T - x T| ≤
      (2 * π) ^ 2 / 6 * |x T| ^ 3 + (E + ω₀ * η * Real.exp (ω₀ * η)) / (2 * π) := by
  intro c y v ω₀ T
  let t := fun T => (((x T + h T) / (J + 2) : ℝ) : ℂ) + ζ T
  have hy : conjugateBranches c slotRecoverySign
      (fun T => (slotRecoverySign T : ℂ) * Complex.I * t T) = y :=
    triplePackedInputs_perturbed hm hev hα hc hJ x h ζ
  have he : unpackEvalOutputs hm α F t 0 = v := by
    unfold v
    rw [← hy]
    simpa only [conjugateBranches, Pi.zero_apply, map_zero, ite_self, add_zero, c] using
      unpackEvalOutputs_eq_full_arrays hm α F hconj t 0
  rw [← he]
  exact evalRecovery hm hev hα hc x h ζ hx hh hζ hη hF T

/-- Both completed input arrays may be evaluated in their entirety.
The resulting error bound holds without a separate conjugation hypothesis
on the evaluation graph. -/
theorem ScalarApproximation.evalRecovery_full {m N : ℕ} {α : Fin m → ℂ}
    {a : EvalScale.Input} {E₀ E η : ℝ} (ha : ScalarApproximation a N E₀ E)
    (hm : 3 ≤ m) (hev : Even m) (hα : Function.Injective α) (hc : ∀ i, conj (α i) = α i.rev)
    (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ)
    (ζ : powersetCard (Fin m) 3 → ℂ) (hx : ∀ T, |x T| ≤ 1 / 8)
    (hh : ∀ T, |(h T : ℝ)| ≤ N) (hζ : ∀ T, ‖ζ T‖ ≤ η) (hη : η ≤ 1 / 2 ^ 24) :
    let c := subsetConjugation 3 (Fin.revPerm : Equiv.Perm (Fin m))
    let y := triplePackedInputs hm α N x h +
      conjugateBranches c slotRecoverySign (fun T => (slotRecoverySign T : ℂ) * Complex.I * ζ T)
    let v := unpackSlotBranches hm α (fun T => a.value (y.1 T) ^ 64 - 1)
      (fun T => a.value (y.2 T) ^ 64 - 1)
    let ω₀ := 2 * π * ((N : ℝ) + 2)
    ∀ T, |v T - x T| ≤
      (2 * π) ^ 2 / 6 * |x T| ^ 3 + (E + ω₀ * η * Real.exp (ω₀ * η)) / (2 * π) :=
  evalRecovery_arrays (Nat.cast_nonneg N) a.conj_value (fun _ => ha.rectangleBound)
    hm hev hα hc x h ζ hx hh hζ hη

end RSF

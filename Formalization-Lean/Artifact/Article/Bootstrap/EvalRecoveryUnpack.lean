import Artifact.Article.Transforms.PackingRecovery
import Artifact.Support.LinearAlgebra.BranchRecovery

/-! # Real coefficient recovery from two arbitrary branches -/

noncomputable section
namespace RSF
open RSFBase Matrix Set
open scoped ComplexConjugate Real Classical

variable {m : ℕ} {α : Fin m → ℂ}

/-- Use the first branch on the selected representatives and the second on their mates. -/
def slotRecoverySign (T : powersetCard (Fin m) 3) : ℝ :=
  if T ∈ slotReps (Equiv.refl (Fin m)) Fin.revPerm 3 then 1 else -1

theorem slotRecoverySign_cases (T : powersetCard (Fin m) 3) :
    slotRecoverySign T = 1 ∨ slotRecoverySign T = -1 := by
  unfold slotRecoverySign
  split <;> simp

theorem slotRecoverySign_eq_one_iff (T : powersetCard (Fin m) 3) :
    slotRecoverySign T = 1 ↔ T ∈ slotReps (Equiv.refl (Fin m)) Fin.revPerm 3 := by
  unfold slotRecoverySign
  split <;> simp_all
  norm_num

theorem slotRecoverySign_packing (hev : Even m) (T : powersetCard (Fin m) 3) :
    slotPackingSign m 3 T = (slotRecoverySign T : ℂ) * Complex.I := by
  rcases slotPackingSign_odd hev (by decide : Odd 3) T with ⟨ht,he⟩ | ⟨ht,he⟩ <;>
    simp [slotRecoverySign, ht, he]

theorem slotRecoverySign_conj (hev : Even m) (T : powersetCard (Fin m) 3) :
    slotRecoverySign (subsetConjugation 3 Fin.revPerm T) = -slotRecoverySign T := by
  have he := slotPackingSign_conj m 3 T
  rw [slotRecoverySign_packing hev, slotRecoverySign_packing hev, map_mul,
    Complex.conj_ofReal, Complex.conj_I] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg]
  apply mul_right_cancel₀ Complex.I_ne_zero
  rw [← he, mul_neg, neg_mul]

/-- The displayed sign is the one used by the actual forward matrix transform. -/
theorem triplePackedInputs_selected (hm : 3 ≤ m) (hev : Even m)
    (hα : Function.Injective α) (hc : ∀ i, conj (α i) = α i.rev) {J : ℝ} (hJ : 0 ≤ J)
    (x : powersetCard (Fin m) 3 → ℝ) (h : powersetCard (Fin m) 3 → ℤ)
    (T : powersetCard (Fin m) 3) :
    let y := triplePackedInputs hm α J x h
    (if slotRecoverySign T = 1 then y.1 T else y.2 T) =
      (slotRecoverySign T : ℂ) * Complex.I * (((x T + h T) / (J + 2) : ℝ) : ℂ) := by
  intro y
  let c := subsetConjugation 3 (Fin.revPerm : Equiv.Perm (Fin m))
  have hi : Function.Involutive c := subsetConjugation_involutive 3 Fin.revPerm (fun i => Fin.rev_rev i)
  rcases slotRecoverySign_cases T with ht | ht
  · rw [ite_eq_left ht, ht, Complex.ofReal_one, one_mul]
    exact congrArg Prod.fst (triplePackedInputs_pair hm hev hα hc hJ x h T
      ((slotRecoverySign_eq_one_iff T).mp ht)).1
  · have ht' : slotRecoverySign (c T) = 1 := by
      rw [show slotRecoverySign (c T) = -slotRecoverySign T from slotRecoverySign_conj hev T,
        ht, neg_neg]
    have he := congrArg Prod.snd (triplePackedInputs_pair hm hev hα hc hJ x h (c T)
      ((slotRecoverySign_eq_one_iff _).mp ht')).2
    change y.2 (c (c T)) = -Complex.I * (((x (c (c T)) + h (c (c T))) / (J + 2) : ℝ) : ℂ) at he
    rw [hi T] at he
    rw [ite_eq_right (by rw [ht]; norm_num), ht, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    exact he

/-- The two inverse interpolations followed by the real-only last layer. -/
def unpackSlotBranches (hm : 3 ≤ m) (α : Fin m → ℂ)
    (a b : powersetCard (Fin m) 3 → ℂ) : powersetCard (Fin m) 3 → ℝ :=
  unpackRealOutput (schurMatrix hm α) (compound 3 ((Real.sqrt m : ℂ)⁻¹ • vandermonde α))
    (slotPackingSign m 3) (schurDelta 3 (Real.sqrt m)⁻¹ α) a b

/-- Arbitrary conjugate-compatible inputs recover just the selected scalar,
including any additive changes already made to the two output arrays. -/
theorem evalRecovery_unpack (hm : 3 ≤ m) (hev : Even m)
    (hα : Function.Injective α) (hc : ∀ i, conj (α i) = α i.rev)
    (a b : powersetCard (Fin m) 3 → ℂ)
    (ha : ConjVector (subsetConjugation 3 Fin.revPerm) a)
    (hb : ConjVector (subsetConjugation 3 Fin.revPerm) b) (T : powersetCard (Fin m) 3) :
    unpackSlotBranches hm α a b T =
      (-(slotRecoverySign T : ℂ) * Complex.I *
        (if slotRecoverySign T = 1 then a T else b T)).re / (2 * π) := by
  have hr : (Real.sqrt m)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  exact unpack_real_output (slotPackingSign_conj m 3) (schurDelta_triple_conj hc _)
    (schurDelta_ne_zero hα hr) (schurMatrix hm α) _ (isUnit_det_schurMatrix hm hα)
    (conj_schurMatrix hm hc) (normalizedV_compound_schur hm hα)
    ha hb T (slotRecoverySign_cases T) (slotRecoverySign_packing hev T)

/-- The two conjugate completions of the selected polynomial outputs. The
complex inputs t and additive offsets e may vary independently at each index. -/
def unpackEvalOutputs (hm : 3 ≤ m) (α : Fin m → ℂ) (F : ℂ → ℂ)
    (t e : powersetCard (Fin m) 3 → ℂ) : powersetCard (Fin m) 3 → ℝ :=
  let r := fun T => F ((slotRecoverySign T : ℂ) * Complex.I * t T) ^ 64 - 1 + e T
  let p := conjugateBranches (subsetConjugation 3 Fin.revPerm) slotRecoverySign r
  unpackSlotBranches hm α p.1 p.2

/-- The pointwise recovery formula after six squarings, subtraction and any
additive perturbation on the selected branch. -/
theorem evalRecovery_unpack_perturbed (hm : 3 ≤ m) (hev : Even m)
    (hα : Function.Injective α) (hc : ∀ i, conj (α i) = α i.rev) (F : ℂ → ℂ)
    (t e : powersetCard (Fin m) 3 → ℂ) (T : powersetCard (Fin m) 3) :
    unpackEvalOutputs hm α F t e T =
      (-(slotRecoverySign T : ℂ) * Complex.I *
        (F ((slotRecoverySign T : ℂ) * Complex.I * t T) ^ 64 - 1 + e T)).re / (2 * π) := by
  let c := subsetConjugation 3 (Fin.revPerm : Equiv.Perm (Fin m))
  let r := fun U => F ((slotRecoverySign U : ℂ) * Complex.I * t U) ^ 64 - 1 + e U
  let p := conjugateBranches c slotRecoverySign r
  have hi : Function.Involutive c := subsetConjugation_involutive 3 Fin.revPerm (fun i => Fin.rev_rev i)
  obtain ⟨ha, hb⟩ := conjVector_conjugateBranches hi slotRecoverySign_cases (slotRecoverySign_conj hev) r
  change unpackSlotBranches hm α p.1 p.2 T = _
  rw [evalRecovery_unpack hm hev hα hc p.1 p.2 ha hb]
  unfold p
  rw [conjugateBranches_selected]

end RSF

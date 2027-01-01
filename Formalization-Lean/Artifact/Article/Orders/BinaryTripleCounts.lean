import Artifact.Support.Combinatorics.StableTriplesPerm
import Artifact.Support.RootSubsetFields.LabelLift
import Mathlib.Algebra.CharP.Frobenius
import Artifact.Article.Arithmetic.TripleReduction
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime

/-! # Fixed labelled triples for the degree-74 trinomial in characteristic two -/

namespace RSF

variable {F : Type*} [Field F] {x : F} {s : ℕ}

/-- Except for 0 and 1, every root has multiplicative order 73. -/
theorem orderOf_eq_73_of_pow74 (h : x ^ 74 = x) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    orderOf x = 73 := by
  let _ : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  apply orderOf_eq_prime _ h1
  apply mul_right_cancel₀ h0
  rw [← pow_succ, one_mul]
  exact h

theorem pow74_binary_fixed_eq_zero_or_one (h : x ^ 74 = x) (hs : ¬ 73 ∣ 2 ^ s - 1)
    (hf : x ^ (2 ^ s) = x) : x = 0 ∨ x = 1 := by
  by_contra! hn
  apply hs
  rw [← orderOf_eq_73_of_pow74 h hn.1 hn.2, orderOf_dvd_iff_pow_eq_one]
  apply mul_right_cancel₀ hn.1
  rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 ^ s from Nat.one_le_pow _ _ (by decide)),
    one_mul, hf]

/-- Short periods for nontrivial roots. A fixed point or two-cycle is
impossible, and a three-cycle requires s equal to three or six. -/
theorem binary_short_periods (hs : 1 ≤ s) (hs' : s < 9) :
    (¬ 73 ∣ 2 ^ s - 1) ∧ (¬ 73 ∣ 2 ^ (s * 2) - 1) ∧
      (73 ∣ 2 ^ (s * 3) - 1 → s = 3 ∨ s = 6) := by
  have h : ∀ j : Fin 9, 1 ≤ j.val →
      (¬ 73 ∣ 2 ^ j.val - 1) ∧ (¬ 73 ∣ 2 ^ (j.val * 2) - 1) ∧
      (73 ∣ 2 ^ (j.val * 3) - 1 → j.val = 3 ∨ j.val = 6) := by decide
  exact h ⟨s, hs'⟩ hs

end RSF

namespace RSF
open Polynomial RootSubsetFields RSFBase

variable {ι L : Type*} [Fintype ι] [Field L] [CharP L 2] {s : ℕ}

/-- Before the ninth iterate the only stable triples are three-cycles,
which can occur only for the third and sixth iterates. -/
theorem binary_stable_triples_short (α : ι → L)
    (hprod : subsetPoly α Finset.univ = X ^ 74 - X)
    (hinj : Function.Injective α) (hc : Nat.card ι = 74)
    (hs : 1 ≤ s) (hs' : s < 9) :
    {T : Set.powersetCard ι 3 | (subsetPoly α T.val).map (iterateFrobenius L 2 s) =
      subsetPoly α T.val}.ncard ≤ if s = 3 ∨ s = 6 then 24 else 0 := by
  let τ := iterateFrobenius L 2 s
  have hα : Nat.card ι ≤ (Set.range α).ncard + 1 := by
    rw [Set.ncard_range_of_injective hinj]
    omega
  have hf : (subsetPoly α Finset.univ).map τ = subsetPoly α Finset.univ := by
    rw [hprod, Polynomial.map_sub, Polynomial.map_pow, map_X]
  obtain ⟨σ, hσ, hfix, hdup⟩ := exists_subsetPoly_label_lift hα hf
  have hv : ∀ i, α (σ i) = (α i) ^ (2 ^ s) := fun i =>
    (hσ i).symm.trans (iterateFrobenius_def 2 s _)
  have hpow (i : ι) : α i ^ 74 = α i := by
    have hr := isRoot_subsetPoly_univ α i
    rwa [hprod, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero] at hr
  obtain ⟨h1, h2, h3⟩ := binary_short_periods hs hs'
  have hn : {i | σ i = i}.ncard ≤ 2 := by
    have hmap : Set.MapsTo α {i | σ i = i} ({0, 1} : Set L) := by
      intro i hi
      exact pow74_binary_fixed_eq_zero_or_one (hpow i) h1
        ((hv i).symm.trans (congrArg α (show σ i = i from hi)))
    exact (Set.ncard_le_ncard_of_injOn α hmap hinj.injOn).trans_eq (Set.ncard_pair zero_ne_one)
  have hempty (r : ℕ) (hr : ¬ 73 ∣ 2 ^ (s * r) - 1) :
      {i | (σ ^ r) i = i ∧ σ i ≠ i}.ncard = 0 := by
    have h : {i | (σ ^ r) i = i ∧ σ i ≠ i} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro i ⟨hi, hni⟩
      apply hni
      apply hfix
      have hfix' : α i ^ (2 ^ (s * r)) = α i := by rw [← label_perm_pow hv r i, hi]
      rcases pow74_binary_fixed_eq_zero_or_one (hpow i) hr hfix' with h | h <;> simp [h]
    rw [h, Set.ncard_empty]
  have he : {T : Set.powersetCard ι 3 | (subsetPoly α T.val).map (iterateFrobenius L 2 s) =
      subsetPoly α T.val} = {T : Set.powersetCard ι 3 | T.val.map σ.toEmbedding = T.val} := by
    ext T
    exact map_subsetPoly_eq_self_iff_label_stable hα hσ hdup T
  rw [he]
  refine (ncard_stable_triples_le σ).trans ?_
  rw [Nat.choose_eq_zero_of_lt (show {i | σ i = i}.ncard < 3 by omega), hempty 2 h2,
    Nat.zero_div, Nat.mul_zero, zero_add, zero_add]
  split
  · have hu := Set.ncard_le_card {i | (σ ^ 3) i = i ∧ σ i ≠ i}
    omega
  · next hne => rw [hempty 3 (fun h => hne (h3 h)), Nat.zero_div]

/-- Shorter periods use fewer than one third of all binary pairs. -/
theorem binary_short_period_sum_lt (s : ℕ) :
    3 * (∑ j ∈ Finset.Ico 1 s, (2 ^ j) ^ 2) < (2 ^ s) ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases hs : 1 ≤ s
    · rw [Finset.sum_Ico_succ_top hs, pow_succ' 2 s, mul_pow]
      omega
    · have he : s = 0 := by omega
      simp [he]

/-- The binary case of the counting bound, including every shorter period. -/
theorem binary_stable_triples_add_short_period_lt (α : ι → L)
    (hprod : subsetPoly α Finset.univ = X ^ 74 - X)
    (hinj : Function.Injective α) (hc : Nat.card ι = 74) (hs : 1 ≤ s) :
    {T : Set.powersetCard ι 3 | (subsetPoly α T.val).map (iterateFrobenius L 2 s) =
      subsetPoly α T.val}.ncard + (∑ j ∈ Finset.Ico 1 s, (2 ^ j) ^ 2) < (2 ^ s) ^ 2 := by
  have hsum := binary_short_period_sum_lt s
  by_cases h9 : s < 9
  · have hu := binary_stable_triples_short α hprod hinj hc hs h9
    split at hu
    · have hl : 64 ≤ (2 ^ s) ^ 2 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ s by omega)) 2
      omega
    · omega
  · have hu := Set.ncard_le_card {T : Set.powersetCard ι 3 |
        (subsetPoly α T.val).map (iterateFrobenius L 2 s) = subsetPoly α T.val}
    rw [Set.powersetCard.card, hc, show Nat.choose 74 3 = 64824 by decide] at hu
    have hl : 262144 ≤ (2 ^ s) ^ 2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ s by omega)) 2
    omega

/-- Coefficient formulation for a complete labelling of the trinomial in
characteristic two. The labels can be taken in any splitting field. -/
theorem binary_fixed_triples_add_short_period_lt (α : ι → L)
    (hprod : subsetPoly α Finset.univ = X ^ 74 - X + C (2 : L))
    (hinj : Function.Injective α) (hc : Nat.card ι = 74) (hs : 1 ≤ s) :
    {T : Set.powersetCard ι 3 | ∀ n, (subsetPoly α T.val).coeff n ^ (2 ^ s) =
      (subsetPoly α T.val).coeff n}.ncard + (∑ j ∈ Finset.Ico 1 s, (2 ^ j) ^ 2) <
        (2 ^ s) ^ 2 := by
  have h2 : (2 : L) = 0 := by rw [← Nat.cast_two, CharP.cast_eq_zero L 2]
  rw [h2, map_zero, add_zero] at hprod
  have he : {T : Set.powersetCard ι 3 | ∀ n, (subsetPoly α T.val).coeff n ^ (2 ^ s) =
      (subsetPoly α T.val).coeff n} =
      {T : Set.powersetCard ι 3 | (subsetPoly α T.val).map (iterateFrobenius L 2 s) =
        subsetPoly α T.val} := by
    ext T
    simp only [Set.mem_ofPred_eq, Polynomial.ext_iff, coeff_map, iterateFrobenius_def]
  rw [he]
  exact binary_stable_triples_add_short_period_lt α hprod hinj hc hs

/-- In the two exceptional short periods the orbit construction attains the
upper bound. Iterating the third Frobenius twice gives the sixth. -/
theorem binary_stable_triples_short_eq (α : ι → L)
    (hprod : subsetPoly α Finset.univ = X ^ 74 - X)
    (hinj : Function.Injective α) (hc : Nat.card ι = 74)
    (hs : 1 ≤ s) (hs' : s < 9) :
    {T : Set.powersetCard ι 3 | (subsetPoly α T.val).map (iterateFrobenius L 2 s) =
      subsetPoly α T.val}.ncard = if s = 3 ∨ s = 6 then 24 else 0 := by
  refine le_antisymm (binary_stable_triples_short α hprod hinj hc hs hs') ?_
  split
  · have hl : 24 ≤ {T : Set.powersetCard ι 3 |
        (subsetPoly α T.val).map (iterateFrobenius L 2 3) = subsetPoly α T.val}.ncard :=
      stable_triples_pow74_lower α hprod hinj hc
    refine hl.trans (Set.ncard_le_ncard ?_)
    intro T hT
    change (subsetPoly α T.val).map (iterateFrobenius L 2 3) = subsetPoly α T.val at hT
    change (subsetPoly α T.val).map (iterateFrobenius L 2 s) = subsetPoly α T.val
    rcases ‹s = 3 ∨ s = 6› with rfl | rfl
    · exact hT
    · rw [show 6 = 3 + 3 by rfl, iterateFrobenius_add, ← Polynomial.map_map, hT, hT]
  · exact Nat.zero_le _

end RSF

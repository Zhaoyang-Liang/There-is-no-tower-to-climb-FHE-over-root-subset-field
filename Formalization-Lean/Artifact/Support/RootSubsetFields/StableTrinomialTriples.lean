import Artifact.Support.RootSubsetFields.LabelLift
import Artifact.Support.Polynomial.FixedRootRatios
import Artifact.Support.Combinatorics.StableTriples
import Artifact.Support.Combinatorics.StableTriplesPerm
import Mathlib.Algebra.CharP.Lemmas

/-! # Frobenius-stable triples among the labelled roots of a trinomial -/

namespace RootSubsetFields
open Polynomial RSFBase

variable {ι L : Type*} [Field L] {α : ι → L} {σ : Equiv.Perm ι} {q m p s : ℕ}

/-- Values of labels fixed by the r-th power of the permutation satisfy
the equation for the corresponding power of Frobenius. -/
theorem pow_fixed_of_label_fixed (hσ : ∀ i, α i ^ q = α (σ i)) (r : ℕ)
    (x : L) (hx : x ∈ α '' {i | (σ ^ r) i = i}) : x ^ (q ^ r) = x := by
  obtain ⟨i, hi, rfl⟩ := hx
  have : α i ^ (q ^ r) = α ((σ ^ r) i) := by
    clear hi
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ q, pow_mul, ih, hσ, pow_succ' σ, Equiv.Perm.mul_apply]
  rw [this, show (σ ^ r) i = i from hi]

variable [Fintype ι]

/-- Distinct values of the fixed labels obey the root-pair bound over each
extension. The ambient field can be infinite. -/
theorem pair_count_fixed_label_values {a : L} (hm : 0 < m) (ha : a ≠ 0)
    (hf : subsetPoly α Finset.univ = X ^ m - X + C a)
    (hq : 2 ≤ q) (hσ : ∀ i, α i ^ q = α (σ i)) {r : ℕ} (hr : 0 < r) :
    let b := (α '' {i | (σ ^ r) i = i}).ncard
    b * (b - 1) ≤ q ^ r - 2 := by
  intro b
  refine ncard_trinomial_pow_fixed (hq.trans (Nat.le_self_pow hr.ne' q)) hm ha ?_
    (pow_fixed_of_label_fixed hσ r)
  rintro _ ⟨i, _, rfl⟩
  have he := isRoot_subsetPoly_univ α i
  rw [hf, Polynomial.IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_C] at he
  linear_combination he

/-- Among all triples of labels, including the two copies of a possible
double root, pairs of exact period suffice for those with fixed coefficients. -/
theorem stable_trinomial_triples_add_short_period_lt
    [CharP L p] (hp : 3 ≤ p) (hs : 1 ≤ s) (hm : 0 < m)
    (hα : Nat.card ι ≤ (Set.range α).ncard + 1)
    (hf : subsetPoly α Finset.univ = X ^ m - X + C (2 : L)) :
    {T : Set.powersetCard ι 3 |
      ∀ n, (subsetPoly α T.val).coeff n ^ (p ^ s) = (subsetPoly α T.val).coeff n}.ncard +
      (∑ j ∈ Finset.Ico 1 s, (p ^ j) ^ 2) < (p ^ s) ^ 2 := by
  let _ : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero L p).resolve_right (by omega)⟩
  let φ := iterateFrobenius L p s
  have hφ : (subsetPoly α Finset.univ).map φ = subsetPoly α Finset.univ := by
    rw [hf, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]
  obtain ⟨σ, hσ, _, hd⟩ := exists_subsetPoly_label_lift hα hφ
  have hstab : {T : Set.powersetCard ι 3 |
      ∀ n, (subsetPoly α T.val).coeff n ^ (p ^ s) = (subsetPoly α T.val).coeff n} =
      {T : Set.powersetCard ι 3 | T.val.map σ.toEmbedding = T.val} := by
    ext T
    simp only [Set.mem_ofPred_eq, ← map_subsetPoly_eq_self_iff_label_stable hα hσ hd T,
      Polynomial.ext_iff, Polynomial.coeff_map, φ, iterateFrobenius_def]
  rw [hstab]
  have h2 : (2 : L) ≠ 0 := by
    rw [← Nat.cast_two, Ne, CharP.cast_eq_zero_iff L p 2]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have hq : 2 ≤ p ^ s := (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) _)
  have hσ' : ∀ i, α i ^ (p ^ s) = α (σ i) := hσ
  have ha := pair_count_fixed_label_values hm h2 hf hq hσ' (by decide : 0 < 1)
  have hb := pair_count_fixed_label_values hm h2 hf hq hσ' (by decide : 0 < 2)
  have hc := pair_count_fixed_label_values hm h2 hf hq hσ' (by decide : 0 < 3)
  simp only [pow_one] at ha
  refine stableTripleBound_add_short_period_lt hp hs ha hb hc ((ncard_stable_triples_le σ).trans ?_) le_rfl
  have hn := ncard_fixed_labels_le hα σ
  exact Nat.add_le_add (Nat.add_le_add (Nat.choose_le_choose _ hn)
    (Nat.mul_le_mul hn (Nat.div_le_div_right (ncard_moving_labels_le hd 2))))
    (Nat.div_le_div_right (ncard_moving_labels_le hd 3))

end RootSubsetFields

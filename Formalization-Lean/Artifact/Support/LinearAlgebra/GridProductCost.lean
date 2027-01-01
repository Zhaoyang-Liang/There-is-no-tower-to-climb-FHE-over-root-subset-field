import Artifact.Support.LinearAlgebra.GridAxisPass
import Artifact.Support.Combinatorics.ChooseBounds
import Artifact.Support.Combinatorics.ReplacementBounds
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Defs

/-! # A serial field-operation and storage budget for a grid product

A scalar field operation, a read and a write each cost one. The budgets F, G
and W are for one forward transform, one inverse transform and their common
scratch-space bound on a single line. The bounds include normalization.
The schedule visits one line at a time. Integer index generation, integer
bit complexity, prime selection and construction of the transform plans are
outside this per-prime field-element model.
-/

noncomputable section
namespace RSFBase.GridProductCost
open Set
variable {k m n C L S F G W : ℕ}

/-- One visit for each permutation and each increasing tuple. For the
monomial-symmetric input a repeated target can skip the second write. -/
abbrev PermutationVisits (k n : ℕ) := Equiv.Perm (Fin k) × powersetCard (Fin n) k

/-- High powers on every line, indexed by t-m for m ≤ t < 2m-k. -/
abbrev ReductionVisits (k m n : ℕ) := GridLines k n × Fin (m - k)

theorem permutationVisits_card (k n : ℕ) :
    Nat.card (PermutationVisits k n) = k.factorial * n.choose k := by
  rw [PermutationVisits, Nat.card_prod, compressedProducts_count,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

theorem reductionVisits_card (k m n : ℕ) :
    Nat.card (ReductionVisits k m n) = k * n ^ (k - 1) * (m - k) := by
  rw [ReductionVisits, Nat.card_prod, gridLines_card, Nat.card_fin]

/-- Every high exponent is inside the padded array. Both destinations are
low, so they cannot feed another high exponent during the same pass. -/
theorem reduction_indices (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n)
    (t : Fin (m - k)) :
    m ≤ m + t.val ∧ m + t.val < n ∧ t.val < m ∧ t.val + 1 < m := by
  omega

theorem permutationVisits_le_grid (k n : ℕ) :
    Nat.card (PermutationVisits k n) ≤ n ^ k := by
  rw [permutationVisits_card, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow _ _

theorem line_entries (hk : 1 ≤ k) :
    Nat.card (GridLines k n) * n = k * n ^ k := by
  rw [gridLines_card, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]

/-- Field operations and transfers outside of the transform black boxes.
Initialize three arrays. Each pair of expansion visits uses two reads,
two writes and at most one negation. Each increasing frequency uses two
reads, a product and a write, followed by a signed copy per permutation.
A reduction uses three reads, three writes, one doubling, one addition
and one subtraction. Extraction uses one read and one write per output. -/
def otherWork (k m n : ℕ) : ℕ :=
  3 * Nat.card (Fin k → Fin n) +
  5 * Nat.card (PermutationVisits k m) +
  4 * Nat.card (powersetCard (Fin n) k) +
  3 * Nat.card (PermutationVisits k n) +
  9 * Nat.card (ReductionVisits k m n) +
  2 * Nat.card (powersetCard (Fin m) k)

/-- Gathering and scattering each line each cost n reads and n writes.
Two forward sweeps and one inverse sweep use the same line index set. -/
def transformWork (k n F G : ℕ) : ℕ :=
  Nat.card (GridLines k n) * (2 * (F + 4 * n) + (G + 4 * n))

def work (k m n F G : ℕ) : ℕ :=
  otherWork k m n + transformWork k n F G

/-- Reserve all three grids, both inputs and the extracted output, and a
compressed product table. The reusable temporary area holds two line
buffers plus W scratch elements, or three scalars for a reduction. -/
def space (k m n W : ℕ) : ℕ :=
  3 * Nat.card (Fin k → Fin n) +
  3 * Nat.card (powersetCard (Fin m) k) +
  Nat.card (powersetCard (Fin n) k) + max (2 * n + W) 3

theorem work_eq :
    work k m n F G =
      3 * n ^ k + 5 * (k.factorial * m.choose k) + 4 * n.choose k +
      3 * (k.factorial * n.choose k) + 9 * (k * n ^ (k - 1) * (m - k)) +
      2 * m.choose k + k * n ^ (k - 1) * (2 * (F + 4 * n) + (G + 4 * n)) := by
  simp only [work, otherWork, transformWork, Nat.card_fun, Nat.card_fin, permutationVisits_card,
    reductionVisits_card, compressedProducts_count, gridLines_card]

theorem space_eq :
    space k m n W =
      3 * n ^ k + 3 * m.choose k + n.choose k + max (2 * n + W) 3 := by
  simp only [space, Nat.card_fun, Nat.card_fin, compressedProducts_count]


theorem otherWork_le (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n) :
    otherWork k m n ≤ (17 + 9 * k) * n ^ k := by
  have hg := Nat.pow_le_pow_left (by omega : m ≤ n) k
  have h1 := (permutationVisits_le_grid k m).trans hg
  have h2 := permutationVisits_le_grid k n
  have h3 : Nat.card (powersetCard (Fin n) k) ≤ n ^ k := by
    rw [compressedProducts_count]
    exact Nat.choose_le_pow _ _
  have h4 : Nat.card (powersetCard (Fin m) k) ≤ n ^ k := by
    rw [compressedProducts_count]
    exact (Nat.choose_le_pow _ _).trans hg
  have hred : Nat.card (ReductionVisits k m n) ≤ k * n ^ k := by
    rw [ReductionVisits, Nat.card_prod, Nat.card_fin]
    exact (Nat.mul_le_mul_left _ (by omega : m - k ≤ n)).trans_eq
      (line_entries (n := n) (by omega : 1 ≤ k))
  rw [otherWork, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  calc
    _ ≤ 3 * n ^ k + 5 * n ^ k + 4 * n ^ k + 3 * n ^ k +
        9 * (k * n ^ k) + 2 * n ^ k := by gcongr
    _ = _ := by ring

theorem transformWork_le (hk : 1 ≤ k) (hF : F ≤ L * (n * Nat.clog 2 n))
    (hG : G ≤ L * (n * Nat.clog 2 n)) :
    transformWork k n F G ≤ (12 * k + 3 * L * k * Nat.clog 2 n) * n ^ k := by
  unfold transformWork
  calc
    _ ≤ Nat.card (GridLines k n) *
        (2 * (L * (n * Nat.clog 2 n) + 4 * n) + (L * (n * Nat.clog 2 n) + 4 * n)) := by
      gcongr
    _ = (12 + 3 * L * Nat.clog 2 n) * (Nat.card (GridLines k n) * n) := by ring
    _ = _ := by rw [line_entries hk]; ring

theorem gridPoints_le (h : k ≤ m) (hnC : n ≤ C * m) :
    n ^ k ≤ (C * k) ^ k * m.choose k := by
  calc
    _ ≤ (C * m) ^ k := Nat.pow_le_pow_left hnC _
    _ = C ^ k * m ^ k := mul_pow _ _ _
    _ ≤ C ^ k * (k ^ k * m.choose k) :=
      Nat.mul_le_mul_left _ (pow_le_pow_mul_choose h)
    _ = _ := by rw [mul_pow, mul_assoc]

theorem rank_ge (hk : 1 ≤ k) (h : k < m) : m ≤ m.choose k :=
  (Nat.choose_one_right m).symm.trans_le (choose_le_of_between hk h)

theorem clog_grid_le (hk : 1 ≤ k) (h : k < m) (hnC : n ≤ C * m) :
    Nat.clog 2 n ≤ (Nat.clog 2 C + 1) * Nat.clog 2 (m.choose k) := by
  have hr := rank_ge hk h
  have hlog := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < m.choose k)
  calc
    _ ≤ Nat.clog 2 C + Nat.clog 2 (m.choose k) := by
      apply Nat.clog_le_of_le_pow
      rw [pow_add]
      exact hnC.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _)
        (hr.trans (Nat.le_pow_clog (by decide : 1 < 2) _)))
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hlog) _

def workFactor (k C L : ℕ) : ℕ :=
  (17 + 21 * k + 3 * L * k * (Nat.clog 2 C + 1)) * (C * k) ^ k

def spaceFactor (k C S : ℕ) : ℕ := (10 + S) * (C * k) ^ k

/-- A uniform bound for any padding and single-line implementations
meeting the displayed hypotheses. No lower bound on the characteristic
or specialization of the transform radix enters the count. -/
theorem work_le (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n)
    (hnC : n ≤ C * m) (hF : F ≤ L * (n * Nat.clog 2 n))
    (hG : G ≤ L * (n * Nat.clog 2 n)) :
    work k m n F G ≤ workFactor k C L * (m.choose k * Nat.clog 2 (m.choose k)) := by
  have hk1 : 1 ≤ k := by omega
  have hr := rank_ge hk1 h
  have hlog := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < m.choose k)
  have ht := clog_grid_le hk1 h hnC
  have hg := gridPoints_le h.le hnC
  calc
    _ ≤ (17 + 9 * k) * n ^ k + (12 * k + 3 * L * k * Nat.clog 2 n) * n ^ k :=
      Nat.add_le_add (otherWork_le hk h hn) (transformWork_le hk1 hF hG)
    _ = (17 + 21 * k + 3 * L * k * Nat.clog 2 n) * n ^ k := by ring
    _ ≤ ((17 + 21 * k) * Nat.clog 2 (m.choose k) +
        3 * L * k * ((Nat.clog 2 C + 1) * Nat.clog 2 (m.choose k))) *
        ((C * k) ^ k * m.choose k) :=
      Nat.mul_le_mul (Nat.add_le_add (Nat.le_mul_of_pos_right _ hlog)
        (Nat.mul_le_mul_left _ ht)) hg
    _ = _ := by unfold workFactor; ring

theorem space_le (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n)
    (hnC : n ≤ C * m) (hW : W ≤ S * n) :
    space k m n W ≤ spaceFactor k C S * m.choose k := by
  have hn0 : 0 < n := by omega
  have h1 := (Nat.choose_le_pow m k).trans (Nat.pow_le_pow_left (by omega : m ≤ n) k)
  have h2 := Nat.choose_le_pow n k
  have h3 : n ≤ n ^ k := by
    simpa using Nat.pow_le_pow_right hn0 (by omega : 1 ≤ k)
  have h4 : max (2 * n + W) 3 ≤ (3 + S) * n ^ k := by
    apply max_le
    · rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul (by decide) h3)
        (hW.trans (Nat.mul_le_mul_left _ h3))
    · exact le_trans (by omega : 3 ≤ 3 + S) (Nat.le_mul_of_pos_right _ (pow_pos hn0 _))
  rw [space_eq]
  calc
    _ ≤ 3 * n ^ k + 3 * n ^ k + n ^ k + (3 + S) * n ^ k := by gcongr
    _ = (10 + S) * n ^ k := by ring
    _ ≤ (10 + S) * ((C * k) ^ k * m.choose k) :=
      Nat.mul_le_mul_left _ (gridPoints_le h.le hnC)
    _ = _ := by rw [spaceFactor, mul_assoc]

open Filter Asymptotics

theorem clog_le_logb {N : ℕ} (hN : 2 ≤ N) :
    (Nat.clog 2 N : ℝ) ≤ 2 * Real.logb 2 (N : ℝ) := by
  have hlog : 1 ≤ Real.logb 2 (N : ℝ) := by
    convert Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hN : (2 : ℝ) ≤ N) using 1
    exact (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
  rw [← Real.natCeil_logb_natCast]
  norm_num
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb 2 (N : ℝ))).le.trans (by linarith)

theorem work_le_logb (hk : 2 ≤ k) (h : k < m) (hn : 2 * m - k ≤ n)
    (hnC : n ≤ C * m) (hF : F ≤ L * (n * Nat.clog 2 n))
    (hG : G ≤ L * (n * Nat.clog 2 n)) :
    (work k m n F G : ℝ) ≤
      (2 * workFactor k C L : ℝ) * (m.choose k * Real.logb 2 (m.choose k)) := by
  have hr := rank_ge (by omega : 1 ≤ k) h
  have hlog := clog_le_logb (by omega : 2 ≤ m.choose k)
  calc
    _ ≤ (workFactor k C L : ℝ) * (m.choose k * (Nat.clog 2 (m.choose k) : ℝ)) := by
      exact_mod_cast work_le hk h hn hnC hF hG
    _ ≤ (workFactor k C L : ℝ) * (m.choose k * (2 * Real.logb 2 (m.choose k))) := by
      gcongr
    _ = _ := by ring

variable {α : Type*} {l : Filter α}

theorem work_isBigO (hk : 2 ≤ k) {m n F G : α → ℕ}
    (h : ∀ᶠ t in l, k < m t ∧ 2 * m t - k ≤ n t ∧ n t ≤ C * m t ∧
      F t ≤ L * (n t * Nat.clog 2 (n t)) ∧ G t ≤ L * (n t * Nat.clog 2 (n t))) :
    (fun t => (work k (m t) (n t) (F t) (G t) : ℝ)) =O[l]
      (fun t => ((m t).choose k : ℝ) * Real.logb 2 ((m t).choose k)) := by
  refine IsBigO.of_bound (2 * workFactor k C L) (h.mono ?_)
  rintro t ⟨hm, hn, hc, hf, hg⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (work_le_logb hk hm hn hc hf hg).trans
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity))

theorem space_isBigO (hk : 2 ≤ k) {m n W : α → ℕ}
    (h : ∀ᶠ t in l, k < m t ∧ 2 * m t - k ≤ n t ∧ n t ≤ C * m t ∧ W t ≤ S * n t) :
    (fun t => (space k (m t) (n t) (W t) : ℝ)) =O[l]
      (fun t => ((m t).choose k : ℝ)) := by
  refine IsBigO.of_bound (spaceFactor k C S) (h.mono ?_)
  rintro t ⟨hm, hn, hc, hw⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast space_le hk hm hn hc hw

end RSFBase.GridProductCost

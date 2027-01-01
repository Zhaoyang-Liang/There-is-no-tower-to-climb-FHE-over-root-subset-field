import Artifact.Support.Combinatorics.GridPacking
import Artifact.Article.Arithmetic.TracePowerSums
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Fin.VecNotation

/-! # Finite schedules for the three operation counts

Stage positions include both endpoints. A signed output at the initial
endpoint can be omitted. Counts of all potential adjacent-label blocks are
upper bounds even if some of the actual blocks vanish.
-/

namespace RSF.OperationCost
open RSFBase.GridPacking Set

variable {k m n r ℓ : ℕ}

abbrev Labels (k : ℕ) := Σ a : Fin (k + 1), Grid k a.val (k - a.val)

abbrev Pairs (k : ℕ) := Σ a : Fin k,
  Grid k a.val (k - a.val) × Grid k (a.val + 1) (k - (a.val + 1))

def pairs (k : ℕ) : ℕ :=
  ∑ a ∈ Finset.range k, (k.choose a) ^ 2 * (k.choose (a + 1)) ^ 2

theorem labels_card (k : ℕ) : Nat.card (Labels k) = (2 * k).choose k := by
  rw [Labels, Nat.card_sigma, ← Nat.sum_range_choose_sq,
    ← Fin.sum_univ_eq_sum_range (fun a => (k.choose a) ^ 2)]
  exact Finset.sum_congr rfl fun a _ => card_labels (by omega)

theorem split_outputs_card (k : ℕ) :
    Nat.card (Bool × Labels k) = 2 * (2 * k).choose k := by
  rw [Nat.card_prod, labels_card]
  simp

theorem pairs_card (k : ℕ) : Nat.card (Pairs k) = pairs k := by
  rw [Pairs, Nat.card_sigma, pairs, ← Fin.sum_univ_eq_sum_range
    (fun a => (k.choose a) ^ 2 * (k.choose (a + 1)) ^ 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.card_prod, card_labels (by omega), card_labels (by omega)]

/-- A coordinate of the substituted secret. -/
abbrev Moment (k m : ℕ) := Fin k × Fin (m - k)

/-- The extra option is relinearization. No layer index occurs here. -/
abbrev SharedKeys (k m : ℕ) := Option (Moment k m)

/-- The two directions share one pair of rotation keys per FFT stage. -/
abbrev FFTKeys (h : ℕ) := Option (Bool × Fin h)

theorem moment_card (k m : ℕ) : Nat.card (Moment k m) = k * (m - k) := by
  simp [Moment]

theorem sharedKeys_card (k m : ℕ) : Nat.card (SharedKeys k m) = k * (m - k) + 1 := by
  simp [SharedKeys, Moment, Nat.card_eq_fintype_card]

theorem fftKeys_card (h : ℕ) : Nat.card (FFTKeys h) = 2 * h + 1 := by
  simp [FFTKeys, Nat.card_eq_fintype_card]

/-- The digit and the key component are distinct indices. This is the
number of ring products after summing inputs for each output. -/
theorem switches_card (k m ℓ : ℕ) :
    Nat.card ((Bool × Labels k) × Moment k m × Fin ℓ × Bool) =
      2 * (2 * k).choose k * (k * (m - k) * (ℓ * 2)) := by
  rw [Nat.card_prod, split_outputs_card, Nat.card_prod, moment_card, Nat.card_prod]
  simp

/-- The forward layers start from a real input and reuse it. Backward layers
start with two real inputs, then reuse both. The last row is real only. -/
def layerInputs : Fin 6 → ℕ := ![1, 3, 3, 2, 4, 4]

def layerOutputs : Fin 6 → ℕ := ![2, 2, 2, 2, 2, 1]

abbrev TripleOutputs := Σ i : Fin 6, Fin (layerOutputs i)
abbrev TripleBlocks := Σ i : Fin 6, Fin (layerOutputs i) × Fin (layerInputs i)

theorem tripleOutputs_card : Nat.card TripleOutputs = 11 := by
  rw [TripleOutputs, Nat.card_sigma]
  simp only [Nat.card_fin]
  decide

theorem tripleBlocks_card : Nat.card TripleBlocks = 30 := by
  rw [TripleBlocks, Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin]
  decide

/-- One component and one prime. Precomputation multiplies a column
polynomial by each target polynomial for every digit and frequency pair. -/
abbrev OfflineProducts (ℓ m n : ℕ) :=
  Fin ℓ × Fin m × Moment 3 m × powersetCard (Fin n) 2

/-- Each table entry supplies exactly one multiply-add in the matrix-vector sum. -/
abbrev TableEntries (ℓ m n : ℕ) :=
  Fin ℓ × Fin m × Fin m × powersetCard (Fin n) 2

theorem offlineProducts_card (ℓ m n : ℕ) :
    Nat.card (OfflineProducts ℓ m n) = ℓ * (3 * (m - 3) * m) * n.choose 2 := by
  rw [OfflineProducts, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, moment_card, powersetCard.card, Nat.card_fin]
  ac_rfl

theorem tableEntries_card (ℓ m n : ℕ) :
    Nat.card (TableEntries ℓ m n) = ℓ * m ^ 2 * n.choose 2 := by
  rw [TableEntries, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, powersetCard.card, Nat.card_fin, sq]
  ac_rfl

theorem sliceTransforms_card (ℓ m : ℕ) :
    Nat.card (Fin ℓ × Fin m) = ℓ * m ∧ Nat.card (Fin m) = m := by
  simp

/-- An input index with a nonzero power sum must map to one of the three
distinguished slots. This is uniform in the moment index b. -/
theorem powerSumSupport_card (m b : ℕ) :
    (Finset.univ.filter fun q : Fin m => tracePowerSum m (q.val + b) ≠ 0).card ≤ 3 := by
  let s := ({0, m - 1, m} : Finset ℕ)
  have hs : s.card ≤ 3 := by
    unfold s
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp))))
  refine le_trans (Finset.card_le_card_of_injOn (fun q : Fin m => q.val + b) ?_ ?_) hs
  · intro q hq
    have hn := (Finset.mem_filter.mp hq).2
    simp only [tracePowerSum] at hn
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hn <;> tauto
  · intro q _ t _ h
    exact Fin.ext (Nat.add_right_cancel h)

/-- Restriction to the at most three nonzero terms leaves the sum unchanged. -/
theorem powerSum_sparse {A : Type*} [AddCommGroup A] (b : ℕ) (x : Fin m → A) :
    (∑ q, tracePowerSum m (q.val + b) • x q) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin m => tracePowerSum m (q.val + b) ≠ 0),
        tracePowerSum m (q.val + b) • x q := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro q hq h
  have hz : tracePowerSum m (q.val + b) = 0 := by simpa [hq] using h
  rw [hz, zero_smul]

end RSF.OperationCost

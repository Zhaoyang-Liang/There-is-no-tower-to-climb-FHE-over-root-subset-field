import Artifact.Article.Complexity.OperationBlocks
import Artifact.Article.Complexity.OperationIndices

/-! # Stored weights and peak online workspace

Counts are in field elements. All public tables are persistent and excluded
from the workspace. A fixed allowance A covers the other fixed-circuit
arrays. The active-prime count is r and the digit count is positive.
-/

noncomputable section
namespace RSF.OperationCost
open RSFBase.GridProductCost

variable {p : Line} {k m r ℓ C L S A h : ℕ}

/-- Both directions, four signed blocks per adjacent-label pair, and a
diagonal plus all moment coordinates per block. -/
def gridWeights (k m r : ℕ) : ℕ :=
  8 * pairs k * (1 + k * (m - k)) * (r * m.choose k)

/-- Space for the dense extra-variable calculation, moment arrays, all
split arrays, digit buffers and one ordinary ring multiplication. -/
def gridSpace (p : Line) (k m r ℓ A : ℕ) : ℕ :=
  r * (8 * (k + 1) * p.n ^ (k + 1) +
    (k * (m - k) + 4 * (2 * k).choose k) * m.choose k +
    A * ℓ * m.choose k + space k m p.n p.scratch)

def gridSpaceFactor (k C S A : ℕ) : ℕ :=
  8 * (k + 1) * (gridFactor k C * C) + (k + 4 * (2 * k).choose k) +
    A + spaceFactor k C S

theorem gridWeights_le (hm : 0 < m) :
    gridWeights k m r ≤ (8 * pairs k * (k + 1)) * (r * m * m.choose k) := by
  have ht : 1 + k * (m - k) ≤ (k + 1) * m := by
    rw [add_mul, one_mul, add_comm (k * m)]
    exact Nat.add_le_add hm (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  calc
    _ ≤ 8 * pairs k * ((k + 1) * m) * (r * m.choose k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
    _ = _ := by ac_rfl

theorem gridSpace_le (hp : Fits p k m C L S) :
    gridSpace p k m r ℓ A ≤ gridSpaceFactor k C S A * (r * (m + ℓ) * m.choose k) := by
  have hm : 0 < m := by have := hp.hm; omega
  let U := (m + ℓ) * m.choose k
  have hu : m.choose k ≤ U := Nat.le_mul_of_pos_left _ (by omega)
  have hv : m * m.choose k ≤ U := Nat.mul_le_mul_right _ (by omega)
  have hw : ℓ * m.choose k ≤ U := Nat.mul_le_mul_right _ (by omega)
  have h1 := hp.grid_extra.trans (Nat.mul_le_mul_left _ hv)
  have h2 : (k * (m - k) + 4 * (2 * k).choose k) * m.choose k ≤
      (k + 4 * (2 * k).choose k) * U := by
    rw [add_mul, add_mul k, mul_assoc k]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hv))
      (Nat.mul_le_mul_left _ hu)
  have h3 := (space_le hp.hk hp.hm hp.lower hp.upper hp.hw).trans (Nat.mul_le_mul_left _ hu)
  rw [gridSpace, mul_assoc r, mul_left_comm (gridSpaceFactor _ _ _ _) r]
  apply Nat.mul_le_mul_left
  change _ ≤ gridSpaceFactor k C S A * U
  conv_rhs => rw [gridSpaceFactor, add_mul, add_mul, add_mul, mul_assoc (8 * (k + 1))]
  rw [mul_assoc A]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2)
    (Nat.mul_le_mul_left _ hw)) h3

/-- Two key components for each of the thirty input-output blocks. Extra
public matrices and fixed weights are allowed separately. -/
def tripleWeights (p : Line) (m r ℓ A : ℕ) : ℕ :=
  r * (2 * 30 * (ℓ * m ^ 2 * p.n.choose 2) + 30 * (2 * m ^ 2 + m) + A * m.choose 3)

/-- A serial traversal of the frequency pairs needs input slices,
output slices, line scratch and one input/output vector pair. -/
def tripleSpace (p : Line) (m r ℓ A : ℕ) : ℕ :=
  r * (ℓ * (m * p.n ^ 2) + m * p.n ^ 2 +
    (2 * p.n + p.scratch) + (ℓ * m + m) + A * ℓ * m.choose 3)

def tripleSpaceFactor (C S A : ℕ) : ℕ :=
  gridFactor 3 C + gridFactor 3 C + (2 + S) * gridFactor 3 C + 2 + A

theorem tripleWeights_le (hp : Fits p 3 m C L S) (hℓ : 0 < ℓ) :
    tripleWeights p m r ℓ A ≤ (60 * gridFactor 3 C + 90 + A) * (r * ℓ * m * m.choose 3) := by
  have hm : 0 < m := by have := hp.hm; omega
  have hr := rank_ge (by decide : 1 ≤ 3) hp.hm
  let U := ℓ * m * m.choose 3
  have hmN : m * m.choose 3 ≤ U :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hℓ)
  have hn : m.choose 3 ≤ U := (Nat.le_mul_of_pos_left _ hm).trans hmN
  have h2 : m ^ 2 ≤ U := by
    rw [sq]
    exact (Nat.mul_le_mul_left _ hr).trans hmN
  have h3 : 30 * (2 * m ^ 2 + m) ≤ 90 * U := by
    calc
      _ ≤ 30 * (2 * U + U) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h2) (hr.trans hn))
      _ = _ := by ring
  calc
    _ ≤ r * (2 * 30 * (gridFactor 3 C * U) + 90 * U + A * U) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ hp.table) h3) (Nat.mul_le_mul_left _ hn))
    _ = _ := by unfold U; ring

theorem tripleSpace_le (hp : Fits p 3 m C L S) (hℓ : 0 < ℓ) :
    tripleSpace p m r ℓ A ≤ tripleSpaceFactor C S A * (r * ℓ * m.choose 3) := by
  have hr := rank_ge (by decide : 1 ≤ 3) hp.hm
  let U := ℓ * m.choose 3
  have hu : m.choose 3 ≤ U := Nat.le_mul_of_pos_left _ hℓ
  have h1 := hp.slices.trans (Nat.mul_le_mul_left _ hu)
  have h2 : ℓ * (m * p.n ^ 2) ≤ gridFactor 3 C * U :=
    (Nat.mul_le_mul_left _ hp.slices).trans_eq (by unfold U; ac_rfl)
  have h3 := hp.scratch.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
  have h4 : ℓ * m + m ≤ 2 * U := by
    rw [two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hr) (hr.trans hu)
  calc
    _ ≤ r * (gridFactor 3 C * U + gridFactor 3 C * U + (2 + S) * (gridFactor 3 C * U) +
        2 * U + A * U) := by
      rw [tripleSpace, mul_assoc A]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 h1) h3) h4) le_rfl)
    _ = _ := by unfold U tripleSpaceFactor; ring

/-- In the unfused baseline a stage uses three diagonals in each
direction. The input and output buffers can be reused across stages. -/
def fftWeights (N h r : ℕ) : ℕ := 2 * h * 3 * (r * N)
def fftSpace (N r ℓ A : ℕ) : ℕ := r * (2 * N + A * ℓ * N)

theorem fftWeights_eq {N : ℕ} : fftWeights N h r = 6 * (r * h * N) := by
  unfold fftWeights
  ring

theorem fftSpace_le {N : ℕ} (hℓ : 0 < ℓ) :
    fftSpace N r ℓ A ≤ (2 + A) * (r * ℓ * N) := by
  calc
    _ ≤ r * (2 * (ℓ * N) + A * ℓ * N) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hℓ)) _)
    _ = _ := by ring

end RSF.OperationCost

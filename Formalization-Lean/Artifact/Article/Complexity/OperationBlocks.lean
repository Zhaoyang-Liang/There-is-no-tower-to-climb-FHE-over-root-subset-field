import Artifact.Support.LinearAlgebra.GridProductScale

/-! # Per-prime budgets for the additional grids

All charges refer to field elements and arithmetic on them. Loop indices,
plan generation, prime selection, key generation and offline transforms are
outside the online budget. Padding may be chosen separately for different
primes. The constants bound a single line uniformly.
-/

noncomputable section
namespace RSF.OperationCost
open RSFBase RSFBase.GridProductCost

/-- A length and the operation and scratch budgets of its line transforms. -/
structure Line where
  n : ℕ
  forward : ℕ
  inverse : ℕ
  scratch : ℕ

/-- A common allowance for the length ratio, work factor and scratch factor. -/
structure Fits (p : Line) (k m C L S : ℕ) : Prop where
  hk : 2 ≤ k
  hm : k < m
  lower : 2 * m - k ≤ p.n
  upper : p.n ≤ C * m
  hf : p.forward ≤ L * (p.n * Nat.clog 2 p.n)
  hg : p.inverse ≤ L * (p.n * Nat.clog 2 p.n)
  hw : p.scratch ≤ S * p.n

variable {p : Line} {k m n C L S d ℓ : ℕ}

def logRank (k m : ℕ) : ℕ := Nat.clog 2 (m.choose k)
def unitWork (k m : ℕ) : ℕ := m.choose k * logRank k m
def gridFactor (k C : ℕ) : ℕ := (C * k) ^ k

theorem logRank_pos (hk : 2 ≤ k) (h : k < m) : 0 < logRank k m := by
  have hr := rank_ge (by omega : 1 ≤ k) h
  exact Nat.clog_pos (by decide) (by omega)

theorem rank_le_unitWork (hk : 2 ≤ k) (h : k < m) : m.choose k ≤ unitWork k m :=
  Nat.le_mul_of_pos_right _ (logRank_pos hk h)

theorem Fits.grid (hp : Fits p k m C L S) : p.n ^ k ≤ gridFactor k C * m.choose k :=
  gridPoints_le hp.hm.le hp.upper

theorem Fits.length_le (hp : Fits p k m C L S) : m ≤ p.n := by
  have := hp.lower
  have := hp.hm
  omega

theorem Fits.scratch (hp : Fits p k m C L S) :
    2 * p.n + p.scratch ≤ (2 + S) * (gridFactor k C * m.choose k) := by
  have hk := hp.hk
  have hm := hp.hm
  have hn := hp.length_le
  have hpow : p.n ≤ p.n ^ k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < p.n) (by omega : 1 ≤ k)
  calc
    _ ≤ 2 * p.n + S * p.n := Nat.add_le_add_left hp.hw _
    _ = (2 + S) * p.n := (add_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (hpow.trans hp.grid)

def transformFactor (d C L : ℕ) : ℕ :=
  12 * d + 3 * L * d * (Nat.clog 2 C + 1)

/-- In any dimension the logarithm can be charged against the original
rank. In particular the dimension can be 2 or k+1 instead of k. -/
theorem Fits.transform (hp : Fits p k m C L S) (hd : 1 ≤ d) :
    transformWork d p.n p.forward p.inverse ≤
      transformFactor d C L * (p.n ^ d * logRank k m) := by
  have hk := hp.hk
  have hlog := logRank_pos hk hp.hm
  have ht := clog_grid_le (by omega : 1 ≤ k) hp.hm hp.upper
  calc
    _ ≤ (12 * d + 3 * L * d * Nat.clog 2 p.n) * p.n ^ d :=
      transformWork_le hd hp.hf hp.hg
    _ ≤ (12 * d * logRank k m + 3 * L * d * ((Nat.clog 2 C + 1) * logRank k m)) *
        p.n ^ d := Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_mul_of_pos_right _ hlog)
          (Nat.mul_le_mul_left _ ht))
    _ = _ := by unfold transformFactor; ring

/-- Full pointwise multiplication without frequency compression. Per grid
position reserve twelve transfers or operations for padding, copies, a
product and accumulation. Each axis has at most one high-power visit per
position at nine transfers and operations per visit. -/
def denseWork (p : Line) (d : ℕ) : ℕ :=
  transformWork d p.n p.forward p.inverse + (12 + 9 * d) * p.n ^ d

def denseFactor (d C L : ℕ) : ℕ := transformFactor d C L + (12 + 9 * d)

theorem Fits.dense (hp : Fits p k m C L S) (hd : 1 ≤ d) :
    denseWork p d ≤ denseFactor d C L * (p.n ^ d * logRank k m) := by
  rw [denseWork, denseFactor, add_mul (transformFactor d C L)]
  exact Nat.add_le_add (hp.transform hd)
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (logRank_pos hp.hk hp.hm)))

theorem Fits.grid_extra (hp : Fits p k m C L S) :
    p.n ^ (k + 1) ≤ (gridFactor k C * C) * (m * m.choose k) := by
  rw [pow_succ]
  exact (Nat.mul_le_mul hp.grid hp.upper).trans_eq (by ac_rfl)

/-- Scan all q for each of the k old-root substitutions, storing their
contributions once. For each (a,b) read at most three power-sum entries
and k old-root entries and accumulate the shifted result. -/
def momentVisits (k m : ℕ) : ℕ :=
  k * m ^ (k + 1) + k * (m - k) * (3 + k + 1) * m ^ k

def momentFactor (k : ℕ) : ℕ := (k + k * (3 + k + 1)) * k ^ k

theorem momentVisits_le (h : k ≤ m) :
    momentVisits k m ≤ momentFactor k * (m * m.choose k) := by
  have hg := pow_le_pow_mul_choose h
  rw [momentVisits, pow_succ]
  calc
    _ ≤ k * ((k ^ k * m.choose k) * m) +
        k * m * (3 + k + 1) * (k ^ k * m.choose k) := by gcongr; exact Nat.sub_le _ _
    _ = _ := by unfold momentFactor; ring

/-- For each component and each chosen axis, form F_r on k+1 variables
using reduced public weights, followed by the shared scans. The parameter
A is a uniform charge per scan visit including bounded sparse shifts. -/
def traceWork (p : Line) (k m A : ℕ) : ℕ :=
  2 * k * (denseWork p (k + 1) + A * momentVisits k m)

def traceFactor (k C L A : ℕ) : ℕ :=
  2 * k * (denseFactor (k + 1) C L * (gridFactor k C * C) + A * momentFactor k)

/-- An extra variable is needed for F_r. Its two reduced factors each have
degree below m, so for this schedule we request padding of at least 2m−1. -/
theorem trace_padding {a b : ℕ} (ha : a < m) (hb : b < m) (hn : 2 * m - 1 ≤ n) :
    a + b < n := by omega

/-- Even if both moment powers act on the same coordinate, the combined
shift is below m. In two different coordinates each shift is below m,
so reducing a shifted coefficient has at most four destinations. -/
theorem moment_shift_lt (a : Fin k) (b : Fin (m - k)) (i : Fin m) :
    a.val + b.val < m ∧ i.val + (a.val + b.val) < 2 * m - 1 := by omega

theorem traceWork_le (hp : Fits p k m C L S) (A : ℕ) :
    traceWork p k m A ≤ traceFactor k C L A * (m * unitWork k m) := by
  have hgrid : p.n ^ (k + 1) * logRank k m ≤
      (gridFactor k C * C) * (m * unitWork k m) :=
    (Nat.mul_le_mul_right _ hp.grid_extra).trans_eq (by unfold unitWork; ac_rfl)
  have hscan := (momentVisits_le hp.hm.le).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (rank_le_unitWork hp.hk hp.hm)))
  rw [traceWork, traceFactor, mul_assoc (2 * k), add_mul]
  apply Nat.mul_le_mul_left
  rw [mul_assoc (denseFactor _ _ _), mul_assoc A]
  exact Nat.add_le_add ((hp.dense (by omega : 1 ≤ k + 1)).trans (Nat.mul_le_mul_left _ hgrid))
    (Nat.mul_le_mul_left _ hscan)

/-- Each digit supplies m forward transforms of two variables. Summation
over digits precedes the m inverse transforms. -/
def sliceWork (p : Line) (ℓ m : ℕ) : ℕ :=
  ℓ * m * (Nat.card (GridLines 2 p.n) * (p.forward + 4 * p.n)) +
  m * (Nat.card (GridLines 2 p.n) * (p.inverse + 4 * p.n))

theorem sliceWork_le (p : Line) (m : ℕ) (hℓ : 0 < ℓ) :
    sliceWork p ℓ m ≤ ℓ * m * transformWork 2 p.n p.forward p.inverse := by
  rw [sliceWork, transformWork]
  conv_rhs => rw [mul_add (Nat.card (GridLines 2 p.n)), mul_add (ℓ * m)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hℓ))

theorem Fits.slices (hp : Fits p 3 m C L S) :
    m * p.n ^ 2 ≤ gridFactor 3 C * m.choose 3 := by
  calc
    _ ≤ p.n * p.n ^ 2 := Nat.mul_le_mul_right _ hp.length_le
    _ = p.n ^ 3 := by ring
    _ ≤ _ := hp.grid

theorem Fits.table (hp : Fits p 3 m C L S) :
    ℓ * m ^ 2 * p.n.choose 2 ≤ gridFactor 3 C * (ℓ * m * m.choose 3) := by
  calc
    _ ≤ ℓ * m ^ 2 * p.n ^ 2 := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
    _ = ℓ * m * (m * p.n ^ 2) := by ring
    _ ≤ ℓ * m * (gridFactor 3 C * m.choose 3) := Nat.mul_le_mul_left _ hp.slices
    _ = _ := by ac_rfl

theorem sliceWork_bound (hp : Fits p 3 m C L S) (hℓ : 0 < ℓ) :
    sliceWork p ℓ m ≤ (transformFactor 2 C L * gridFactor 3 C) * (ℓ * unitWork 3 m) := by
  calc
    _ ≤ ℓ * m * transformWork 2 p.n p.forward p.inverse := sliceWork_le _ _ hℓ
    _ ≤ ℓ * m * (transformFactor 2 C L * (p.n ^ 2 * logRank 3 m)) :=
      Nat.mul_le_mul_left _ (hp.transform (by decide))
    _ = transformFactor 2 C L * ℓ * ((m * p.n ^ 2) * logRank 3 m) := by ac_rfl
    _ ≤ transformFactor 2 C L * ℓ * ((gridFactor 3 C * m.choose 3) * logRank 3 m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp.slices)
    _ = _ := by unfold unitWork; ac_rfl

/-- The online cost per component and per matrix. Each multiply-add has
two arithmetic operations, three reads and one write. A bounds the charge
per point for the remaining slice scans, including both reduction axes. -/
def tripleWork (p : Line) (ℓ m A : ℕ) : ℕ :=
  sliceWork p ℓ m + 6 * (ℓ * m ^ 2 * p.n.choose 2) + A * (ℓ * (m * p.n ^ 2))

def tripleFactor (C L A : ℕ) : ℕ :=
  transformFactor 2 C L * gridFactor 3 C + 6 * gridFactor 3 C + A * gridFactor 3 C

theorem tripleWork_le (hp : Fits p 3 m C L S) (hℓ : 0 < ℓ) (A : ℕ) :
    tripleWork p ℓ m A ≤ tripleFactor C L A * (ℓ * m * unitWork 3 m) := by
  have hm : 0 < m := by have := hp.hm; omega
  have hr := rank_le_unitWork hp.hk hp.hm
  have hx : ℓ * unitWork 3 m ≤ ℓ * m * unitWork 3 m :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm)
  have hs := (sliceWork_bound hp hℓ).trans (Nat.mul_le_mul_left _ hx)
  have ht := (hp.table (ℓ := ℓ)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr))
  have hg : ℓ * (m * p.n ^ 2) ≤ gridFactor 3 C * (ℓ * m * unitWork 3 m) := by
    calc
      _ ≤ ℓ * (gridFactor 3 C * m.choose 3) := Nat.mul_le_mul_left _ hp.slices
      _ = gridFactor 3 C * (ℓ * m.choose 3) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hr).trans hx)
  calc
    _ ≤ transformFactor 2 C L * gridFactor 3 C * (ℓ * m * unitWork 3 m) +
        6 * (gridFactor 3 C * (ℓ * m * unitWork 3 m)) +
        A * (gridFactor 3 C * (ℓ * m * unitWork 3 m)) :=
      Nat.add_le_add (Nat.add_le_add hs (Nat.mul_le_mul_left _ ht)) (Nat.mul_le_mul_left _ hg)
    _ = _ := by unfold tripleFactor; ring

end RSF.OperationCost

import Artifact.Article.Complexity.OperationBlocks
import Artifact.Article.Complexity.OperationIndices
import Artifact.Article.Certificates.EvalCircuit
import Artifact.Support.LinearAlgebra.AdditiveCompoundSupport

/-! # Online schedules for the three transformations

One unit is the cost scale of a ring operation on one prime. The constant A
is independent of m, r and the digit count. It bounds the fixed auxiliary
work per ordinary operation (including conversion, additions and rescaling),
the cost of a bounded scan visit and the fixed-circuit overheads in ring
operations per digit. For the FFT baseline A also bounds the cost of its
own ring primitive. Setup and offline transforms are excluded.
-/

noncomputable section
namespace RSF.OperationCost
open RSFBase RSFBase.GridProductCost RSFBase.FusedCircuit EvalCircuit

variable {p : Line} {k m r ℓ C L S A h N : ℕ}

/-- Four component products per full ciphertext multiplication, then one
ring product per digit and key component in each relinearization. A covers
the remaining fixed circuit, public weights, exits and conjugation. -/
def fixedProducts (ℓ A : ℕ) : ℕ := 48 * 4 + 38 * (ℓ * 2) + A * ℓ

theorem fixedProducts_eq (v u : Variant) :
    let z := (cost (circuit v)).parallel (cost (circuit u))
    fixedProducts ℓ A = z.products * 4 + z.relinearizations * (ℓ * 2) + A * ℓ := by
  simp only [circuit_parallel_cost, fixedProducts]

def fixedFactor (A : ℕ) : ℕ := 48 * 4 + 38 * 2 + A

theorem fixedProducts_le (hℓ : 0 < ℓ) : fixedProducts ℓ A ≤ fixedFactor A * ℓ := by
  calc
    _ ≤ 48 * 4 * ℓ + 38 * (ℓ * 2) + A * ℓ :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hℓ) _) _
    _ = _ := by unfold fixedFactor; ring

def ringWork (p : Line) (k m A : ℕ) : ℕ :=
  work k m p.n p.forward p.inverse + A * unitWork k m

def ringFactor (k C L A : ℕ) : ℕ := workFactor k C L + A

theorem ringWork_le (hp : Fits p k m C L S) :
    ringWork p k m A ≤ ringFactor k C L A * unitWork k m := by
  rw [ringWork, ringFactor, add_mul]
  exact Nat.add_le_add_right (work_le hp.hk hp.hm hp.lower hp.upper hp.hf hp.hg) _

/-- Charge four real blocks in each direction for every potential label
pair. The two diagonal components use ordinary ring products. The moments
are accumulated before the switch, hence its index is an output label. -/
def gridProducts (k m ℓ A : ℕ) : ℕ :=
  8 * pairs k * 2 + 4 * (2 * k).choose k * (k * (m - k) * (ℓ * 2)) +
    fixedProducts ℓ A

def gridProductFactor (k A : ℕ) : ℕ :=
  8 * pairs k * 2 + 4 * (2 * k).choose k * (k * 2) + fixedFactor A

theorem gridProducts_le (hm : 0 < m) (hℓ : 0 < ℓ) :
    gridProducts k m ℓ A ≤ gridProductFactor k A * (ℓ * m) := by
  calc
    _ ≤ 8 * pairs k * 2 * (ℓ * m) +
        4 * (2 * k).choose k * (k * m * (ℓ * 2)) + fixedFactor A * ℓ * m :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))))
        ((fixedProducts_le hℓ).trans (Nat.le_mul_of_pos_right _ hm))
    _ = _ := by unfold gridProductFactor; ring

def gridOnline (p : Line) (k m r ℓ A : ℕ) : ℕ :=
  r * (8 * pairs k * traceWork p k m A + gridProducts k m ℓ A * ringWork p k m A)

def gridTimeFactor (k C L A : ℕ) : ℕ :=
  8 * pairs k * traceFactor k C L A + gridProductFactor k A * ringFactor k C L A

theorem gridOnline_le (hp : Fits p k m C L S) (hℓ : 0 < ℓ) :
    gridOnline p k m r ℓ A ≤ gridTimeFactor k C L A * (m * ℓ * (r * unitWork k m)) := by
  have hm : 0 < m := by have := hp.hm; omega
  have hx : m * unitWork k m ≤ ℓ * m * unitWork k m :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hℓ)
  have ht := (traceWork_le hp A).trans (Nat.mul_le_mul_left _ hx)
  calc
    _ ≤ r * (8 * pairs k * (traceFactor k C L A * (ℓ * m * unitWork k m)) +
        (gridProductFactor k A * (ℓ * m)) * (ringFactor k C L A * unitWork k m)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ ht)
        (Nat.mul_le_mul (gridProducts_le hm hℓ) (ringWork_le hp)))
    _ = _ := by unfold gridTimeFactor; ring

/-- The public D terms can be applied row-wise with one diagonal entry
and at most 3(m−3) off-diagonal entries. -/
theorem tripleRow_le {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin m) R)
    (s : Set.powersetCard (Fin m) 3) :
    {t : Set.powersetCard (Fin m) 3 | additiveCompound 3 M s t ≠ 0}.ncard ≤
      3 * (m - 3) + 1 := by
  simpa using additiveCompound_row_ncard_le_succ M s

def tripleVisits (m : ℕ) : ℕ := (3 * (m - 3) + 1) * m.choose 3

theorem tripleVisits_le (hm : 3 < m) (hℓ : 0 < ℓ) :
    tripleVisits m ≤ 4 * (ℓ * m * unitWork 3 m) := by
  have h0 : 3 * (m - 3) + 1 ≤ 4 * (ℓ * m) :=
    le_trans (by omega : 3 * (m - 3) + 1 ≤ 4 * m)
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hℓ))
  exact (Nat.mul_le_mul h0 (rank_le_unitWork (by decide) hm)).trans_eq (by ac_rfl)

/-- Both components per block use stored tables. The public terms pay
for their own sparse passes. -/
def tripleOnline (p : Line) (m r ℓ A : ℕ) : ℕ :=
  r * (2 * 30 * (tripleWork p ℓ m A + A * tripleVisits m) +
    fixedProducts ℓ A * ringWork p 3 m A)

def tripleTimeFactor (C L A : ℕ) : ℕ :=
  2 * 30 * (tripleFactor C L A + A * 4) + fixedFactor A * ringFactor 3 C L A

theorem tripleOnline_le (hp : Fits p 3 m C L S) (hℓ : 0 < ℓ) :
    tripleOnline p m r ℓ A ≤ tripleTimeFactor C L A * (m * ℓ * (r * unitWork 3 m)) := by
  have hm : 0 < m := by have := hp.hm; omega
  have hf : fixedProducts ℓ A ≤ fixedFactor A * ℓ * m :=
    (fixedProducts_le hℓ).trans (Nat.le_mul_of_pos_right _ hm)
  calc
    _ ≤ r * (2 * 30 * (tripleFactor C L A * (ℓ * m * unitWork 3 m) +
        A * (4 * (ℓ * m * unitWork 3 m))) +
        (fixedFactor A * ℓ * m) * (ringFactor 3 C L A * unitWork 3 m)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _
        (Nat.add_le_add (tripleWork_le hp hℓ _) (Nat.mul_le_mul_left _ (tripleVisits_le hp.hm hℓ))))
        (Nat.mul_le_mul hf (ringWork_le hp)))
    _ = _ := by unfold tripleTimeFactor; ring

/-- Two directions of h stages, two rotations with two components per
digit, and three public diagonals with two components per stage. -/
def fftProducts (h ℓ A : ℕ) : ℕ :=
  2 * h * (2 * (ℓ * 2) + 3 * 2) + fixedProducts ℓ A

def fftOnline (N h r ℓ A : ℕ) : ℕ :=
  r * (fftProducts h ℓ A * (A * (N * Nat.clog 2 N)))

def fftTimeFactor (A : ℕ) : ℕ := (2 * (2 * 2 + 3 * 2) + fixedFactor A) * A

theorem fftOnline_le (hh : 0 < h) (hℓ : 0 < ℓ) :
    fftOnline N h r ℓ A ≤ fftTimeFactor A * (h * ℓ * (r * (N * Nat.clog 2 N))) := by
  have he : fftProducts h ℓ A ≤ 2 * h * (2 * (ℓ * 2) + 3 * 2 * ℓ) + fixedFactor A * ℓ * h :=
    Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hℓ) _))
      ((fixedProducts_le hℓ).trans (Nat.le_mul_of_pos_right _ hh))
  exact (Nat.mul_le_mul_left r (Nat.mul_le_mul_right (A * (N * Nat.clog 2 N)) he)).trans_eq
    (by unfold fftTimeFactor; ring)

end RSF.OperationCost

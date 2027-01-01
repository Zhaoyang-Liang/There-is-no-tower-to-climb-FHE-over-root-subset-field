import Artifact.Support.LinearAlgebra.AxisLabels
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Mixed minors for a single axis step

The first block consists of rows of A. The second block consists of rows of the
identity. An axis step replaces one identity row by a row of A.
-/

noncomputable section
namespace RSFBase
open Set Matrix

variable {R : Type*} [CommRing R] {m k n a b : ℕ}

/-- The signed row displacement formula obtained by expanding along the two marked rows. -/
theorem signed_det_eq_det_updateRow
    (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r s : Fin (n + 1))
    (hrs : r.val ≤ s.val) (h : ∀ t c, M (r.succAbove t) c = N (s.succAbove t) c) :
    (-1 : R) ^ (s.val - r.val) * N.det = (M.updateRow r (N s)).det := by
  rw [Matrix.det_succ_row N s, Finset.mul_sum, Matrix.det_succ_row _ r]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : (M.updateRow r (N s)).submatrix r.succAbove c.succAbove =
      N.submatrix s.succAbove c.succAbove := by
    ext t u
    simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne r t), h]
  rw [he, Matrix.updateRow_self, ← mul_assoc, ← mul_assoc, ← pow_add,
    show s.val - r.val + (s.val + c.val) = 2 * (s.val - r.val) + (r.val + c.val) by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Restriction of an identity row to the columns in T. -/
def axisUnitRow (T : powersetCard (Fin m) k) (j : Fin m) : Fin k → R :=
  fun c => (1 : Matrix (Fin m) (Fin m) R) j (axisLabel T c)

/-- The mixed minor matrix. -/
def axisStack (A : Matrix (Fin m) (Fin m) R) (I : powersetCard (Fin m) a)
    (H : powersetCard (Fin m) b) (T : powersetCard (Fin m) k) (h : a + b = k) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r c =>
    if hr : r.val < a then A (axisLabel I ⟨r.val, hr⟩) (axisLabel T c)
    else axisUnitRow T (axisLabel H ⟨r.val - a, by omega⟩) c

theorem axisStack_top (A : Matrix (Fin m) (Fin m) R) (I : powersetCard (Fin m) a)
    (H : powersetCard (Fin m) b) (T : powersetCard (Fin m) k) (h : a + b = k)
    (r c : Fin k) (hr : r.val < a) :
    axisStack A I H T h r c = A (axisLabel I ⟨r.val, hr⟩) (axisLabel T c) := by
  simp only [axisStack, Matrix.of_apply, dite_eq_left hr]

theorem axisStack_bottom (A : Matrix (Fin m) (Fin m) R) (I : powersetCard (Fin m) a)
    (H : powersetCard (Fin m) b) (T : powersetCard (Fin m) k) (h : a + b = k)
    (r : Fin k) (hr : a ≤ r.val) :
    axisStack A I H T h r = axisUnitRow T (axisLabel H ⟨r.val - a, by omega⟩) := by
  funext c
  simp only [axisStack, Matrix.of_apply, dite_eq_right (not_lt.mpr hr)]

private theorem axis_succAbove_val (r : Fin (n + 1)) (t : Fin n) :
    (r.succAbove t).val = if t.val < r.val then t.val else t.val + 1 := by
  split
  next h => rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
  next h => rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h : r ≤ t.castSucc)]; rfl

/-- A marked row can be taken from the bottom block and placed at any position in
the top block. The two ordered enumerations supply exactly the displacement sign. -/
theorem axisStack_signed_det (A : Matrix (Fin m) (Fin m) R)
    (I : powersetCard (Fin m) (a + 1)) (H : powersetCard (Fin m) b)
    (T : powersetCard (Fin m) (a + b + 1)) (i : ↥I.val) (j : ↥H.valᶜ)
    (r : Fin (a + b + 1)) (hr : r.val = (axisMark I i).val) :
    (-1 : R) ^ (a - axisRank i.val I.val + axisRank j.val H.val) *
        (axisStack A (axisErase I i) (axisInsert H j) T (by omega)).det =
      ((axisStack A I H T (by omega)).updateRow r (axisUnitRow T j.val)).det := by
  let q := axisMark _ (axisInserted H j)
  let s : Fin (a + b + 1) := ⟨a + q.val, by omega⟩
  have hs : s.val = a + q.val := rfl
  have hq : q.val = axisRank j.val H.val := axisMark_insert_val H j
  have hrow : axisStack A (axisErase I i) (axisInsert H j) T (by omega) s =
      axisUnitRow T j.val := by
    rw [axisStack_bottom _ _ _ _ _ _ (by omega),
      show (⟨s.val - a, by omega⟩ : Fin (b + 1)) = q from Fin.ext (by dsimp only; omega)]
    unfold q
    rw [axisLabel_axisMark]
    rfl
  rw [axisRank_eq_axisMark, show a - (axisMark I i).val + axisRank j.val H.val =
      s.val - r.val by omega, ← hrow]
  refine signed_det_eq_det_updateRow _ _ _ _ (by omega) fun t c => ?_
  by_cases ht : t.val < a
  · let u : Fin a := ⟨t.val, ht⟩
    have hu : u.val = t.val := rfl
    have hrt : (r.succAbove t).val = ((axisMark I i).succAbove u).val := by
      rw [axis_succAbove_val, axis_succAbove_val, hr, hu]
    have hst : (s.succAbove t).val = u.val := by
      rw [axis_succAbove_val, ite_eq_left (by omega), hu]
    rw [axisStack_top _ _ _ _ _ _ _ (by omega), axisStack_top _ _ _ _ _ _ _ (by omega),
      show (⟨(r.succAbove t).val, by omega⟩ : Fin (a + 1)) =
        (axisMark I i).succAbove u from Fin.ext hrt,
      show (⟨(s.succAbove t).val, by omega⟩ : Fin a) = u from Fin.ext hst,
      axisLabel_erase]
  · let u : Fin b := ⟨t.val - a, by omega⟩
    have hu : u.val = t.val - a := rfl
    have hrt : (r.succAbove t).val = t.val + 1 := by
      rw [axis_succAbove_val, ite_eq_right (by omega)]
    have hst : (s.succAbove t).val = a + (q.succAbove u).val := by
      rw [axis_succAbove_val, axis_succAbove_val]
      split_ifs <;> omega
    rw [axisStack_bottom _ _ _ _ _ _ (by omega), axisStack_bottom _ _ _ _ _ _ (by omega),
      show (⟨(r.succAbove t).val - (a + 1), by omega⟩ : Fin b) =
        u from Fin.ext (by dsimp only; omega),
      show (⟨(s.succAbove t).val - a, by omega⟩ : Fin (b + 1)) =
        q.succAbove u from Fin.ext (by dsimp only; omega),
      axisLabel_insert]

/-- Expansion of a row as a weighted sum of restricted identity rows. The terms
already represented by another row may be omitted, because their determinants vanish. -/
theorem det_eq_axisUnitRow_sum (M : Matrix (Fin k) (Fin k) R) (r : Fin k)
    (T : powersetCard (Fin m) k) (H : powersetCard (Fin m) b) (v : Fin m → R)
    (hr : ∀ c, M r c = v (axisLabel T c))
    (hH : ∀ j ∈ H.val, ∃ s, s ≠ r ∧ M s = axisUnitRow T j) :
    (∑ j : ↥H.valᶜ, v j.val * (M.updateRow r (axisUnitRow T j.val)).det) = M.det := by
  let f : Fin m → R := fun j => v j * (M.updateRow r (axisUnitRow T j)).det
  let D : (Fin k → R) →ₗ[R] R :=
    { toFun := fun u => (M.updateRow r u).det
      map_add' := Matrix.det_updateRow_add M r
      map_smul' := Matrix.det_updateRow_smul M r }
  have hev : (∑ j, v j • axisUnitRow T j) = M r := by
    funext c
    rw [Finset.sum_apply, hr]
    simp [axisUnitRow, Matrix.one_apply]
  calc
    _ = ∑ j ∈ H.valᶜ, f j := Finset.sum_coe_sort H.valᶜ f
    _ = ∑ j, f j := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      obtain ⟨s, hs, hs'⟩ := hH j (by simpa using hj)
      simp only [f, ← hs', Matrix.det_updateRow_eq_zero hs, mul_zero]
    _ = D (∑ j, v j • axisUnitRow T j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (Matrix.det_updateRow_smul M r _ _).symm
    _ = M.det := by
      rw [hev]
      exact congrArg Matrix.det (Matrix.updateRow_eq_self M r)

/-- The unnormalized inner sum for one marked row is the new mixed minor, independently
of the choice of that row. -/
theorem axisStack_det_step (A : Matrix (Fin m) (Fin m) R)
    (I : powersetCard (Fin m) (a + 1)) (H : powersetCard (Fin m) b)
    (T : powersetCard (Fin m) (a + b + 1)) (i : ↥I.val) :
    (∑ j : ↥H.valᶜ, (-1 : R) ^ (a - axisRank i.val I.val + axisRank j.val H.val) *
        A i.val j.val * (axisStack A (axisErase I i) (axisInsert H j) T (by omega)).det) =
      (axisStack A I H T (by omega)).det := by
  let r : Fin (a + b + 1) := ⟨(axisMark I i).val, by omega⟩
  have hr : r.val = (axisMark I i).val := rfl
  let M := axisStack A I H T (by omega)
  have hrow (c : Fin (a + b + 1)) : M r c = A i.val (axisLabel T c) := by
    unfold M
    rw [axisStack_top _ _ _ _ _ _ _ (by omega),
      show (⟨r.val, by omega⟩ : Fin (a + 1)) = axisMark I i from Fin.ext hr,
      axisLabel_axisMark]
  have hH (j : Fin m) (hj : j ∈ H.val) : ∃ s, s ≠ r ∧ M s = axisUnitRow T j := by
    let q := axisMark H ⟨j, hj⟩
    let s : Fin (a + b + 1) := ⟨(a + 1) + q.val, by omega⟩
    have hs : s.val = (a + 1) + q.val := rfl
    refine ⟨s, by omega, ?_⟩
    unfold M
    rw [axisStack_bottom _ _ _ _ _ _ (by omega),
      show (⟨s.val - (a + 1), by omega⟩ : Fin b) = q from Fin.ext (by dsimp only; omega)]
    unfold q
    rw [axisLabel_axisMark]
  refine Eq.trans ?_ (det_eq_axisUnitRow_sum M r T H (A i.val) hrow hH)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm _ (A i.val j.val), mul_assoc, axisStack_signed_det A I H T i j r hr]

end RSFBase

import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Ring.Int

/-! # Maximum absolute coefficient of a finite integer vector -/

namespace RSFBase

variable {ι : Type*} [Fintype ι]

/-- Maximum absolute value, with the zero convention for an empty family. -/
def coefficientHeight (u : ι → ℤ) : ℤ :=
  (Finset.univ.sup fun i => (u i).natAbs : ℕ)

theorem coefficientHeight_nonneg (u : ι → ℤ) : 0 ≤ coefficientHeight u :=
  Int.natCast_nonneg _

theorem abs_le_coefficientHeight (u : ι → ℤ) (i : ι) : |u i| ≤ coefficientHeight u := by
  rw [coefficientHeight, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (Finset.le_sup (f := fun j => (u j).natAbs) (Finset.mem_univ i))

theorem coefficientHeight_le {u : ι → ℤ} {U : ℤ} (hU : 0 ≤ U) (hu : ∀ i, |u i| ≤ U) :
    coefficientHeight u ≤ U := by
  lift U to ℕ using hU
  rw [coefficientHeight, Int.ofNat_le]
  refine Finset.sup_le fun i _ => ?_
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hu i)

end RSFBase

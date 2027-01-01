import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.ValMinAbs

/-! # Centered integer reconstruction from a finite family of residues -/

noncomputable section
namespace RSFBase
open scoped Function

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : Pairwise (Nat.Coprime on p))

/-- Invert the CRT isomorphism and use the centered representative. -/
def centeredCRT (r : ∀ i, ZMod (p i)) : ℤ :=
  ((ZMod.prodEquivPi p hp).symm r).valMinAbs

theorem centeredCRT_eq {x : ℤ} {r : ∀ i, ZMod (p i)}
    (hr : ∀ i, r i = (x : ZMod (p i)))
    (hx : 2 * |x| < ((∏ i, p i : ℕ) : ℤ)) :
    centeredCRT p hp r = x := by
  have hx' := abs_nonneg x
  let _ : NeZero (∏ i, p i) := ⟨by omega⟩
  have he : r = ZMod.prodEquivPi p hp (x : ZMod (∏ i, p i)) := by
    funext i
    rw [ZMod.prodEquivPi_apply, map_intCast, hr]
  rw [centeredCRT, he, RingEquiv.symm_apply_apply, ZMod.valMinAbs_spec, Set.mem_Ioc]
  have := le_abs_self x
  have := neg_le_abs x
  exact ⟨rfl, by omega, by omega⟩

end RSFBase

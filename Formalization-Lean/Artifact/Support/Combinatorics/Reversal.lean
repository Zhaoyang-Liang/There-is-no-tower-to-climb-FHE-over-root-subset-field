import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Group.Even

/-! # Pairing an even number of indices by reversal -/

namespace RSFBase

theorem reversal_pairs {m : ℕ} (h : Even m) :
    ∃ e : Fin (m / 2) × Bool ≃ Fin m, ∀ i, e (i, true) = (e (i, false)).rev := by
  obtain ⟨n, hn⟩ := h
  let a (i : Fin (m / 2)) := Fin.castLE (show m / 2 ≤ m by omega) i
  let f (x : Fin (m / 2) × Bool) : Fin m := if x.2 then (a x.1).rev else a x.1
  have inj : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    have hv := congrArg Fin.val he
    cases b <;> cases c <;> simp [f, a, Fin.val_rev] at hv ⊢ <;> omega
  have hc : Fintype.card (Fin (m / 2) × Bool) = Fintype.card (Fin m) := by
    simp
    omega
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, hc⟩),
    fun _ => rfl⟩

end RSFBase

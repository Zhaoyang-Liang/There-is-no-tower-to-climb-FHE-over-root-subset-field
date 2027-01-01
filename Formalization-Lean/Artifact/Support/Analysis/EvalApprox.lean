import Artifact.Support.Analysis.EvalGraph
import Artifact.Support.Analysis.LaurentApprox

/-! # A fixed-point Laurent enclosure of the whole numerical circuit -/

namespace RSFBase.EvalScale
open LaurentVector

def approxOps (B : ℕ) : Ops Approx :=
  ⟨Approx.const 0 0, Approx.plus, Approx.minus, Approx.times B⟩

def Input.enclosure (a : Input) : Approx :=
  run (approxOps (2 ^ 256)) a.graph (fun i => Approx.const (a.approx i) 1)
    (Approx.const ((2 ^ 256 : ℕ) : ℤ) 0) (Approx.rotated (2 ^ 256))

theorem Input.enclosure_sound (a : Input) {w y : ℂ}
    (hc : ∀ i, |a.effective i - (a.approx i : ℝ) / 2 ^ 256| ≤ 1 / 2 ^ 256)
    (hw : w ≠ 0) (hwr : ‖w‖ ≤ 1 + 32 / 2 ^ 24) (hwi : ‖w⁻¹‖ ≤ 1 + 32 / 2 ^ 24)
    (hy : y = (w-w⁻¹)/2) :
    a.enclosure.Encloses (2^256) w (a.value y) := by
  unfold enclosure value
  refine run_rel _ _ (Approx.Encloses (2 ^ 256) w) _ (Approx.encloses_zero _ _)
    (fun _ _ _ _ h₁ h₂ => h₁.plus hw h₂) (fun _ _ h => h.minus)
    (fun _ _ _ _ h₁ h₂ => h₁.times (by decide) hwr hwi h₂) ?_ ?_ ?_
  · intro i
    exact Approx.encloses_coeff (by decide : 0 < 2 ^ 256) (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hc i)
  · exact Approx.encloses_one (2 ^ 256) w
  · rw [hy]
    exact Approx.encloses_rotated hw

end RSFBase.EvalScale

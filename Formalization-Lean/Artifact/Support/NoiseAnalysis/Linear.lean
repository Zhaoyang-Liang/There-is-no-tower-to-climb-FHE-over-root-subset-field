import Mathlib.Data.Matrix.Basic
import Artifact.Support.NoiseAnalysis.Basic

/-! # Propagation and recombination using the original source coordinates -/

namespace RSFBase.NoiseAnalysis
open Matrix
variable {Ω I J K R : Type*} [Fintype I] [Fintype J] [Semiring R]
    {G : Set Ω} {e f r s : Ω → J → R} {b c : J → R} {A B : Matrix J I R} {X : Ω → I → R}

theorem ExpansionOn.map (h : ExpansionOn G e b A X r) (M : Matrix K J R) :
    ExpansionOn G (fun ω => M *ᵥ e ω) (M *ᵥ b) (M * A) X (fun ω => M *ᵥ r ω) := by
  intro ω hω
  simp only [h ω hω, mulVec_add, mulVec_mulVec]

omit [Fintype J] in
theorem ExpansionOn.add (h : ExpansionOn G e b A X r) (h' : ExpansionOn G f c B X s) :
    ExpansionOn G (e + f) (b + c) (A + B) X (r + s) := by
  intro ω hω
  simp only [Pi.add_apply, h ω hω, h' ω hω, add_mulVec]
  ac_rfl

/-- Each source appears once after summing its coefficients along all paths. -/
theorem combine_paths {D : Type*} (t : Finset D) (P : D → Matrix K J R)
    (M : D → Matrix J I R) (x : I → R) :
    (∑ j ∈ t, P j *ᵥ (M j *ᵥ x)) = (∑ j ∈ t, P j * M j) *ᵥ x := by
  simp only [sum_mulVec, mulVec_mulVec]

/-- A single shared source may cancel entirely. -/
theorem shared_cancel {F : Type*} [Ring F] (M : Matrix K I F) (x : I → F) :
    M *ᵥ x + (-M) *ᵥ x = 0 := by rw [← add_mulVec, add_neg_cancel, zero_mulVec]

end RSFBase.NoiseAnalysis

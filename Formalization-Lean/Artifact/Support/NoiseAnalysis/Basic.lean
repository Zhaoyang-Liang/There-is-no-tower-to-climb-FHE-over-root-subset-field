import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Normed.Ring.Basic

/-! # Exact and bounded error expansions

The same index in the source vector always denotes the same quantity.
The sample space can also be a deterministic set of admissible inputs.
No probability law or independence is part of either definition.
-/

namespace RSFBase.NoiseAnalysis
open Matrix

/-- On the validity set, the error is bias plus a fixed linear part plus residual. -/
def ExpansionOn {Ω I J R : Type*} [Fintype I] [Semiring R] (G : Set Ω)
    (e : Ω → J → R) (b : J → R) (A : Matrix J I R) (X : Ω → I → R)
    (r : Ω → J → R) : Prop :=
  ∀ ω ∈ G, e ω = b + A *ᵥ X ω + r ω

/-- An error envelope local to the event on which the approximation is valid. -/
def ApproxOn {Ω E : Type*} [NormedAddCommGroup E] (G : Set Ω)
    (e L : Ω → E) (d : ℝ) : Prop := ∀ ω ∈ G, ‖e ω - L ω‖ ≤ d

theorem ExpansionOn.approx {Ω I J R : Type*} [Fintype I] [NormedRing R] {G : Set Ω}
    {e r : Ω → J → R} {b : J → R} {A : Matrix J I R} {X : Ω → I → R}
    (h : ExpansionOn G e b A X r) (j : J) {d : ℝ} (hr : ∀ ω ∈ G, ‖r ω j‖ ≤ d) :
    ApproxOn G (fun ω => e ω j) (fun ω => b j + (A *ᵥ X ω) j) d := by
  intro ω hω
  dsimp only
  rw [h ω hω, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
  exact hr ω hω

end RSFBase.NoiseAnalysis

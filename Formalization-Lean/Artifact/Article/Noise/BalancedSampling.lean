import Artifact.Support.Probability.Balanced
import Artifact.Support.NoiseAnalysis.BalancedProjection

/-! # Fixed-weight sign samples, with exactly r of each sign (L34) -/

namespace RSF
open RSFBase NoiseAnalysis Matrix
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Uniform sampling over pairs of disjoint supports. The weight is h = 2r. -/
theorem balanced_slot (a : I → ℂ) {r : ℕ} (hr : 2 * r ≤ Fintype.card I)
    (hn : 1 < Fintype.card I) :
    (𝔼 s : Balanced I r, ‖project a s.entry‖ ^ 2) =
      (2 * r : ℝ) / (Fintype.card I - 1) *
        ((∑ i, ‖a i‖ ^ 2) - ‖∑ i, a i‖ ^ 2 / Fintype.card I) := by
  let _ := Balanced.nonempty hr
  have hs := (Balanced.invariant (I := I) (r := r)).linear_second
    Balanced.zero_sum Balanced.energy hn
  have he (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [he, project_re, project_im, dotProduct, Finset.expect_add_distrib,
    Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib]
  rw [hs (fun i => (a i).re), hs (fun i => (a i).im)]
  ring

end RSF

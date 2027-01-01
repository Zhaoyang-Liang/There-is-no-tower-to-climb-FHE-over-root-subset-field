import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Normed.Field.Basic

/-! # Root localization from a polynomial residual -/

namespace RSFBase
open Polynomial

/-- For a split polynomial, a small residual relative to the derivative
certifies a root in an open ball. Repeated roots are counted with multiplicity
in the logarithmic derivative, so no separability assumption is needed. -/
theorem exists_root_of_residual_lt {F : Type*} [NormedField F] {p : F[X]}
    (hs : p.Splits) {z : F} {δ : ℝ} (hδ : 0 < δ)
    (h : (p.natDegree : ℝ) * ‖p.eval z‖ < δ * ‖p.derivative.eval z‖) :
    ∃ w, p.eval w = 0 ∧ ‖w - z‖ < δ := by
  by_cases hz : p.eval z = 0
  · exact ⟨z, hz, by simpa only [sub_self, norm_zero] using hδ⟩
  have hp : p ≠ 0 := by rintro rfl; exact hz eval_zero
  by_contra hnone
  have hb : ‖p.derivative.eval z‖ / ‖p.eval z‖ ≤ (p.natDegree : ℝ) / δ := by
    rw [← norm_div, hs.eval_derivative_div_eval_of_ne_zero hz]
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map, hs.natDegree_eq_card_roots]
    refine (Multiset.sum_map_le_sum_map _ (fun _ => 1 / δ) ?_).trans_eq ?_
    · intro w hw
      have hw' : δ ≤ ‖w - z‖ :=
        le_of_not_gt (fun hlt => hnone ⟨w, (mem_roots hp).mp hw, hlt⟩)
      rw [Function.comp_apply, norm_div, norm_one, norm_sub_rev]
      exact one_div_le_one_div_of_le hδ hw'
    · rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one_div]
  rw [div_le_div_iff₀ (norm_pos_iff.mpr hz) hδ, mul_comm _ δ] at hb
  exact h.not_ge hb

end RSFBase

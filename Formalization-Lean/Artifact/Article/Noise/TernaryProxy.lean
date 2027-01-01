import Artifact.Support.Probability.EvenMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! # Optimal parameter for the uniform ternary distribution -/

noncomputable section
namespace RSF
open RSFBase Real

theorem ternary_least : IsLeast {v : ℝ | ∀ t : ℝ,
    (exp (-t) + 1 + exp t) / 3 ≤ exp (v*t^2/2)} (2/3) := by
  let w : Fin 2 → ℝ := ![1/3, 2/3]
  let z : Fin 2 → ℝ := ![0, 1]
  have hw (i) : 0 ≤ w i := by fin_cases i <;> norm_num [w]
  have hm : ∑ i, w i = 1 := by norm_num [Fin.sum_univ_two, w]
  have h₂ : evenMoment w z 1 = 2/3 := by norm_num [evenMoment, w, z, Fin.sum_univ_two]
  have hb (i) : z i ^ 2 ≤ 3 * (2/3) := by fin_cases i <;> norm_num [z]
  have h := least_proxy hw hm (z := z) (by
    rw [h₂]
    exact even_of_bounded hw hm (by norm_num) h₂.le hb)
  have he (t) : symmetricMGF w z t = (exp (-t) + 1 + exp t) / 3 := by
    simp [symmetricMGF, w, z, Fin.sum_univ_two, cosh_eq]
    ring
  simp_rw [h₂, he] at h
  exact h

end RSF

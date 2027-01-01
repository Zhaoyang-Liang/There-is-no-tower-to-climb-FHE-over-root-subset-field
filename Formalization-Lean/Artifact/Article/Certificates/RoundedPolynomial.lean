import Artifact.Support.Analysis.EvalPolynomial
import Artifact.Article.Certificates.ScalarApproximation

/-! # Rounded scalar polynomials used in the four data sets -/

namespace RSF
open RSFBase.EvalScale EvalData Polynomial

set_option maxRecDepth 5000 in
theorem rounded_degree_bounds :
    rs64.polynomial.natDegree ≤ 120 ∧ rs74.polynomial.natDegree ≤ 120 ∧
    j850.polynomial.natDegree ≤ 120 ∧ rs10.polynomial.natDegree ≤ 120 :=
  ⟨rs64.natDegree_le.trans (by decide +kernel), rs74.natDegree_le.trans (by decide +kernel),
    j850.natDegree_le.trans (by decide +kernel), rs10.natDegree_le.trans (by decide +kernel)⟩

/-- State both certified errors using ordinary polynomial evaluation. -/
theorem ScalarApproximation.as_polynomial {a : Input} {J : ℕ} {E₀ E₆ : ℝ}
    (h : ScalarApproximation a J E₀ E₆) (t : ℂ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hre : |t.re| ≤ ((J : ℝ) + 1 / 8) / ((J : ℝ) + 2) + 1 / 2 ^ 24)
    (him : |t.im| ≤ 1 / 2 ^ 24) :
    let y := (ε : ℂ) * Complex.I * t
    let ω₀ := (2 * Real.pi * ((J : ℝ) + 2) : ℝ)
    ‖aeval y a.polynomial - Complex.exp (((ω₀ / 64 : ℝ) : ℂ) * y)‖ ≤ E₀ ∧
      ‖aeval y a.polynomial ^ 64 - Complex.exp ((ε : ℂ) * Complex.I * (ω₀ : ℂ) * t)‖ ≤ E₆ := by
  intro y ω₀
  rw [a.polynomial_apply]
  exact h t ε hε hre him

end RSF

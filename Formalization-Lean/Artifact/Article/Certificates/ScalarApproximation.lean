import Artifact.Article.Certificates.EvalBudget
import Artifact.Article.Certificates.EvalGraphStructure
import Artifact.Article.Certificates.EvalPower

/-! # Scalar approximation for the four public polynomial schedules

Both signs and the entire complex rectangle are quantified. The only
rounding in this statement is the actual compilation of public weights.
-/

namespace RSF
open RSFBase.EvalScale EvalData

/-- Initial approximation at reduced frequency and the result after six squares. -/
def ScalarApproximation (a : Input) (J : ℕ) (E₀ E₆ : ℝ) : Prop :=
  ∀ (t : ℂ) (ε : ℝ), ε = 1 ∨ ε = -1 →
    |t.re| ≤ ((J : ℝ) + 1 / 8) / ((J : ℝ) + 2) + 1 / 2 ^ 24 →
    |t.im| ≤ 1 / 2 ^ 24 →
    let y := (ε : ℂ) * Complex.I * t
    let ω₀ := (2 * Real.pi * ((J : ℝ) + 2) : ℝ)
    ‖a.value y - Complex.exp (((ω₀ / 64 : ℝ) : ℂ) * y)‖ ≤ E₀ ∧
      ‖a.value y ^ 64 - Complex.exp ((ε : ℂ) * Complex.I * (ω₀ : ℂ) * t)‖ ≤ E₆

theorem scalar_rs64 : ScalarApproximation rs64 800 (3731 / 10^15) (2388 / 10^13) := by
  intro t ε hε hre him y ω₀
  have he := rs64_budget.sound rs64_effective reference800_valid (Or.inl rfl) hre him hε
  have hs : ‖rs64.value y - Complex.exp (((ω₀ / 64 : ℝ) : ℂ) * y)‖ ≤ 373014327 / 10 ^ 20 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, taylorOmega, y, ω₀] using he
  refine ⟨hs.trans (by norm_num), ?_⟩
  simp only [ω₀, Nat.cast_ofNat] at hs ⊢
  exact evalPower_rs64 hε him hs

theorem scalar_rs74 : ScalarApproximation rs74 800 (3552 / 10^15) (2274 / 10^13) := by
  intro t ε hε hre him y ω₀
  have he := rs74_budget.sound rs74_effective reference800_valid (Or.inl rfl) hre him hε
  have hs : ‖rs74.value y - Complex.exp (((ω₀ / 64 : ℝ) : ℂ) * y)‖ ≤ 3552 / 10 ^ 15 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, taylorOmega, y, ω₀] using he
  refine ⟨hs, ?_⟩
  simp only [ω₀, Nat.cast_ofNat] at hs ⊢
  exact evalPower_rs74 hε him hs

theorem scalar_j850 : ScalarApproximation j850 850 (7952 / 10^14) (5091 / 10^12) := by
  intro t ε hε hre him y ω₀
  have he := j850_budget.sound j850_effective reference850_valid (Or.inr rfl) hre him hε
  have hs : ‖j850.value y - Complex.exp (((ω₀ / 64 : ℝ) : ℂ) * y)‖ ≤ 7952 / 10 ^ 14 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, taylorOmega, y, ω₀] using he
  refine ⟨hs, ?_⟩
  simp only [ω₀, Nat.cast_ofNat] at hs ⊢
  exact evalPower_j850 hε him hs

theorem scalar_rs10 : ScalarApproximation rs10 800 (3552 / 10^15) (2274 / 10^13) := by
  intro t ε hε hre him y ω₀
  have he := rs10_budget.sound rs10_effective reference800_valid (Or.inl rfl) hre him hε
  have hs : ‖rs10.value y - Complex.exp (((ω₀ / 64 : ℝ) : ℂ) * y)‖ ≤ 3552 / 10 ^ 15 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, taylorOmega, y, ω₀] using he
  refine ⟨hs, ?_⟩
  simp only [ω₀, Nat.cast_ofNat] at hs ⊢
  exact evalPower_rs74 hε him hs

/-- The four rows, with the number of fitted forms checked against the actual graph. -/
theorem scalar_approximation :
    (MatchesCore rs64 .forms24 ∧ ScalarApproximation rs64 800 (3731 / 10^15) (2388 / 10^13)) ∧
    (MatchesCore rs74 .forms22 ∧ ScalarApproximation rs74 800 (3552 / 10^15) (2274 / 10^13)) ∧
    (MatchesCore j850 .forms23 ∧ ScalarApproximation j850 850 (7952 / 10^14) (5091 / 10^12)) ∧
    (MatchesCore rs10 .forms22 ∧ ScalarApproximation rs10 800 (3552 / 10^15) (2274 / 10^13)) :=
  ⟨⟨rs64_matches, scalar_rs64⟩, ⟨rs74_matches, scalar_rs74⟩,
    ⟨j850_matches, scalar_j850⟩, ⟨rs10_matches, scalar_rs10⟩⟩

end RSF

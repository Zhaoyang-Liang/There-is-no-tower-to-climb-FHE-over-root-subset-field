import Artifact.Article.Bootstrap.EvalRecoveryScalar
import Artifact.Article.Encoding.SlotWeighting
import Artifact.Support.NoiseAnalysis.Squaring

/-! # Combining scalar approximation, arithmetic and return errors (L50, L51) -/

noncomputable section
namespace RSF
open RSFBase NoiseAnalysis
open scoped Real

theorem six_squarings (z : ℂ) (a : ℕ → ℂ) :
    squareError z a 6 =
      (∑ i ∈ Finset.range 7, (2:ℂ) ^ (6-i) * z ^ (64-2^i) * squareInjection z a i) +
      ∑ i ∈ Finset.range 6, (2:ℂ) ^ (6-(i+1)) * z ^ (64-2^(i+1)) * squareError z a i ^ 2 :=
  repeated_squaring z a 6

theorem last_subtraction (z : ℂ) (a : ℕ → ℂ) (r : ℂ) {d₀ wsub : ℝ} {w : ℕ → ℝ}
    (h₀ : ‖squareError z a 0‖ ≤ d₀) (hw : ∀ i < 6, ‖squareInjection z a (i+1)‖ ≤ w (i+1))
    (hr : ‖r - (a 6 - 1)‖ ≤ wsub) :
    ‖r - (z ^ 64 - 1)‖ ≤ squareBound z d₀ w 6 + wsub := by
  rw [show r - (z ^ 64 - 1) = squareError z a 6 + (r - (a 6 - 1)) by
    change _ = (a 6 - z ^ 64) + _
    ring]
  exact (norm_add_le _ _).trans (add_le_add (repeated_squaring_bound _ _ h₀ hw) hr)

def recover (ε : ℝ) (r : ℂ) : ℝ := (-(ε : ℂ) * Complex.I * r).re / (2 * π)

theorem recover_sub_le {ε : ℝ} (he : ε = 1 ∨ ε = -1) (r s : ℂ) :
    |recover ε r - recover ε s| ≤ ‖r - s‖ / (2 * π) := by
  rw [recover, recover, ← sub_div, ← Complex.sub_re, ← mul_sub, abs_div,
    abs_of_pos (by positivity : 0 < 2 * π)]
  refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (by positivity)
  rcases he with rfl | rfl <;> simp

variable {I : Type*} [Fintype I]

/-- StC is compared on the same computed values. -/
theorem recovery_operation (ε : I → ℝ) (r rhat : I → ℂ) (xhat d : I → ℝ)
    (he : ∀ i, ε i = 1 ∨ ε i = -1) (hd : ∀ i, ‖rhat i - r i‖ ≤ d i)
    {Eret : ℝ} (hr : l2 (xhat - fun i => recover (ε i) (rhat i)) ≤ Eret) :
    l2 (xhat - fun i => recover (ε i) (r i)) ≤ l2 d / (2 * π) + Eret := by
  refine (l2_sub xhat (fun i => recover (ε i) (rhat i)) _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ hr
  have h (i) : |recover (ε i) (rhat i) - recover (ε i) (r i)| ≤
      (2 * π)⁻¹ * d i := by
    rw [← div_eq_inv_mul]
    exact (recover_sub_le (he i) _ _).trans (div_le_div_of_nonneg_right (hd i) (by positivity))
  refine (l2_le (x := (fun i => recover (ε i) (rhat i)) -
    fun i => recover (ε i) (r i)) h).trans_eq ?_
  rw [l2_scale, abs_of_pos (by positivity : 0 < (2 * π)⁻¹), div_eq_inv_mul]

def evalBase (F : ℂ → ℂ) (J x ε : ℝ) (h : ℤ) (ζ : ℂ) :=
  F ((ε : ℂ) * Complex.I * ((((x + h) / (J + 2) : ℝ) : ℂ) + ζ))

def evalOutput (F : ℂ → ℂ) (J x ε : ℝ) (h : ℤ) (ζ : ℂ) :=
  evalBase F J x ε h ζ ^ 64 - 1

def schurBudget (x : I → ℝ) (J η E Ein Eop : ℝ) : ℝ :=
  let ω₀ := 2 * π * (J + 2)
  Ein + (2 * π) ^ 2 / 6 * ‖x‖ ^ 2 * l2 x +
    √(Fintype.card I) / (2 * π) * (E + ω₀ * η * Real.exp (ω₀ * η)) + Eop

theorem schur_accuracy (F : ℂ → ℂ) (x₀ x xhat ε : I → ℝ) (h : I → ℤ) (ζ : I → ℂ)
    {J η ηmax E Ein Eop : ℝ} (hJ : 0 ≤ J) (hη : 0 ≤ η) (hE : 0 ≤ E)
    (hx : ∀ i, |x i| ≤ 1 / 8) (hh : ∀ i, |(h i : ℝ)| ≤ J)
    (hζ : ∀ i, ‖ζ i‖ ≤ η) (hm : η ≤ ηmax) (he : ∀ i, ε i = 1 ∨ ε i = -1)
    (hF : ∀ i, EvalRectangleBound F J (ε i) E ηmax) (hin : l2 (x - x₀) ≤ Ein)
    (hop : l2 (xhat - fun i => recover (ε i) (evalOutput F J (x i) (ε i) (h i) (ζ i))) ≤ Eop) :
    l2 (xhat - x₀) ≤ schurBudget x J η E Ein Eop := by
  let y := fun i => recover (ε i) (evalOutput F J (x i) (ε i) (h i) (ζ i))
  let ω₀ := 2 * π * (J + 2)
  let d := (E + ω₀ * η * Real.exp (ω₀ * η)) / (2 * π)
  have hpt (i) : |(y - x) i| ≤ (2 * π) ^ 2 / 6 * |x i| ^ 3 + d :=
    evalRecovery_scalar (hx i) (hh i) (hζ i) hm (he i) (hF i)
  have hy := l2_cubic_add (by positivity) (by unfold d ω₀; positivity) hpt
  refine (l2_sub xhat y x₀).trans ((add_le_add hop
    ((l2_sub y x x₀).trans (add_le_add hy hin))).trans_eq ?_)
  unfold schurBudget d ω₀
  ring

end RSF

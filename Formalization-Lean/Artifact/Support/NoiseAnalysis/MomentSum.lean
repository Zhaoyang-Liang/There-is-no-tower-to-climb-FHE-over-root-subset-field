import Artifact.Support.Probability.EvenConvolution
import Artifact.Support.NoiseAnalysis.GridProduct

/-! # Moment comparison for linear forms of independent symmetric sources

The sum rule only needs one summand to have vanishing odd moments.
Here the reference space is finite. Later it can be used to compare
moments on a different, possibly infinite, probability space.
-/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory ProbabilityTheory Matrix

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def EvenProxy (μ : Measure Ω) (X : Ω → ℝ) (v : ℝ) : Prop :=
  ∀ n : ℕ, ∫ ω, X ω ^ (2*n) ∂μ ≤ evenMajorant v n

def OddVanish (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ n : ℕ, ∫ ω, X ω ^ (2*n+1) ∂μ = 0

theorem GridLaw.scaled {X : Ω → ℝ} {q : ℕ} (h : GridLaw μ q X) (hq : 0 < q) (a : ℝ) :
    OddVanish μ (fun ω => a * X ω) ∧ EvenProxy μ (fun ω => a * X ω) (a^2/12) := by
  constructor
  · intro n
    have he := (h.neg (fun x => (a*x)^(2*n+1))).2.trans (h (fun x => (a*x)^(2*n+1))).2.symm
    have ho : Odd (2*n+1) := ⟨n,rfl⟩
    simp only [mul_neg, ho.neg_pow, integral_neg] at he
    linarith
  · intro n
    simp_rw [mul_pow]
    rw [integral_const_mul, (h (fun x => x^(2*n))).2, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (midpoint_moments hq n) (by positivity :
      0 ≤ (a^2)^n)) ?_
    rw [evenMajorant, evenMajorant, show a^2/12 = a^2*(1/12) by ring, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (gridVariance_nonneg hq) (gridVariance_le _) _) (by positivity))
      (by positivity)

variable [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]

theorem EvenProxy.add {X Y : Ω → ℝ} {v w : ℝ} (hX : EvenProxy μ X v)
    (hY : EvenProxy μ Y w) (ho : OddVanish μ X) (hi : IndepFun X Y μ) :
    EvenProxy μ (fun ω => X ω + Y ω) (v+w) := by
  intro n
  let a := fun l ω => X ω ^ l * Y ω ^ (2*n-l) * ((2*n).choose l:ℝ)
  have ha (l : ℕ) : (∫ ω, a l ω ∂μ) =
      (∫ ω, X ω ^ l ∂μ) * (∫ ω, Y ω ^ (2*n-l) ∂μ) * ((2*n).choose l:ℝ) := by
    have hi' : IndepFun (fun ω => X ω ^ l) (fun ω => Y ω ^ (2*n-l)) μ :=
      hi.comp (φ := fun x => x^l) (ψ := fun x => x^(2*n-l)) (by fun_prop) (by fun_prop)
    unfold a
    rw [integral_mul_const]
    exact congrArg (· * ((2*n).choose l:ℝ)) (hi'.integral_mul_eq_mul_integral
      Integrable.of_finite.aestronglyMeasurable Integrable.of_finite.aestronglyMeasurable)
  simp_rw [add_pow]
  rw [integral_finsetSum (f := a) _ (fun _ _ => Integrable.of_finite),
    sum_even_only (fun l => ∫ ω, a l ω ∂μ) n (fun l _ => by rw [ha, ho, zero_mul, zero_mul]),
    evenMajorant_add]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ha, ← Nat.mul_sub]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul (hX k) (hY (n-k)) ?_ ?_
  · exact integral_nonneg fun ω => by rw [pow_mul]; positivity
  · exact (integral_nonneg (fun ω => by rw [pow_mul]; positivity)).trans (hX k)

theorem independent_sum_moments {X : I → Ω → ℝ} {v : I → ℝ}
    (hi : iIndepFun X μ) (ho : ∀ i, OddVanish μ (X i)) (he : ∀ i, EvenProxy μ (X i) (v i))
    (s : Finset I) : EvenProxy μ (fun ω => ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    cases n with
    | zero => simp [evenMajorant_zero]
    | succ n => simp [evenMajorant, zero_pow]
  | @insert i s hn ih =>
    simp_rw [Finset.sum_insert hn]
    have hd := (hi.indepFun_finsetSum_of_notMem (fun _ => measurable_of_finite _) hn).symm
    exact (he i).add ih (ho i) (by
      rw [show (fun ω => ∑ j ∈ s, X j ω) = ∑ j ∈ s, X j by
        funext ω; rw [Finset.sum_apply]]
      exact hd)

theorem grid_dot_moments [Fintype I] {X : I → Ω → ℝ} {q : ℕ} (hq : 0 < q)
    (hi : iIndepFun X μ) (hu : ∀ i, GridLaw μ q (X i)) (b : I → ℝ) :
    EvenProxy μ (fun ω => b ⬝ᵥ (fun i => X i ω)) ((∑ i, b i^2)/12) := by
  have hd := hi.comp (fun i x => b i*x) (fun i => measurable_const.mul measurable_id)
  rw [Finset.sum_div]
  exact independent_sum_moments hd (fun i => ((hu i).scaled hq (b i)).1)
    (fun i => ((hu i).scaled hq (b i)).2) _

end RSFBase.NoiseAnalysis

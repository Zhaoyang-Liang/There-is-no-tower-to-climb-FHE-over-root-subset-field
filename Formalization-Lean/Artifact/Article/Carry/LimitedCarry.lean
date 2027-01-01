import Artifact.Article.Carry.CarryBounds
import Artifact.Support.NoiseAnalysis.Limited

/-! # Limited joint uniformity suffices for the row tests (n:prop:limited) -/

noncomputable section
namespace RSF.Carry
open RSFBase RSFBase.NoiseAnalysis Matrix MeasureTheory
open scoped Nat

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    {q r : ℕ} [NeZero q] {Y : Ω → I → Fin q} {d : ℝ}

def momentBound (r : ℕ) (a d : ℝ) : ℝ :=
  (Finset.range (r+1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
    (fun l => ((2*l-1)‼ : ℝ) * (a/(12*d^2))^l)

theorem momentBound_le_one (r : ℕ) (a d : ℝ) : momentBound r a d ≤ 1 := by
  unfold momentBound
  refine (Finset.inf'_le _ (Finset.mem_range.mpr (by omega : 0 < r+1))).trans_eq ?_
  simp

theorem moment_tail [IsFiniteMeasure μ] (hu : LimitedUniform μ (2*r) Y) (b : I → ℝ)
    (hd : 0 < d) :
    μ.real {ω | d ≤ |b ⬝ᵥ fun i => RSFBase.midpoint (Y ω i)|} ≤
      momentBound r (energy b) d := by
  unfold momentBound
  apply Finset.le_inf'
  intro l hl
  have hl' : l ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  obtain ⟨hi, he⟩ := hu.dot_moment hl' b
  let X := fun ω => b ⬝ᵥ (fun i => RSFBase.midpoint (Y ω i))
  have hm := mul_meas_ge_le_integral_of_nonneg (f := fun ω => X ω^(2*l))
    (Filter.Eventually.of_forall fun ω => by change 0 ≤ X ω^(2*l); rw [pow_mul]; positivity)
    hi (d^(2*l))
  have hp : 0 < d^(2*l) := by positivity
  have hs : {ω | d ≤ |X ω|} ⊆ {ω | d^(2*l) ≤ X ω^(2*l)} := by
    intro ω hω
    change d ≤ |X ω| at hω
    have h := pow_le_pow_left₀ hd.le hω (2*l)
    simpa only [Set.mem_ofPred_eq, pow_mul, sq_abs] using h
  refine (measureReal_mono hs).trans (le_trans ((le_div_iff₀' hp).mpr (hm.trans he)) ?_)
  unfold evenMajorant energy
  rw [pow_mul d, mul_div_assoc, ← div_pow, div_div]

variable [Fintype J] [IsFiniteMeasure μ] {b : J → I → ℝ} {V : Set Ω}
    {H : Ω → J → ℤ} {z c : ℝ}

theorem limited_carry (hu : LimitedUniform μ (2*r) Y)
    (hr : residualBound V H b (fun ω i => RSFBase.midpoint (Y ω i)) c)
    (hd : 0 < threshold z c) :
    μ.real (V ∩ large H z) ≤ ∑ j with 0 < energy (b j),
      momentBound r (energy (b j)) (threshold z c) :=
  (measureReal_mono (large_subset hr z)).trans
    (crosses_le hd _ (fun j _ => moment_tail hu (b j) hd))

end RSF.Carry

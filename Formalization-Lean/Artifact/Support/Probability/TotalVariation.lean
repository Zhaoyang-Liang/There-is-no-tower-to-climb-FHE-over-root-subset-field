import Artifact.Support.Probability.PMFAverage
import Artifact.Support.Probability.ConditionalUniform

/-! # Total variation and affine transport on a finite ring

We take the supremum of the absolute discrepancy over all events. This
convention gives distance one for two distinct point masses.
-/

noncomputable section
namespace RSFBase.DiscreteLaw
open Set

variable {Ω R H : Type*}

def tv (p r : PMF R) : ℝ := ⨆ A : Set R, |prob p A - prob r A|

private theorem diff_le_one (p r : PMF R) (A : Set R) : |prob p A - prob r A| ≤ 1 :=
  abs_le.mpr ⟨by linarith [prob_nonneg p A,prob_le_one r A],
    by linarith [prob_nonneg r A,prob_le_one p A]⟩

theorem diff_le_tv (p r : PMF R) (A : Set R) : |prob p A - prob r A| ≤ tv p r :=
  le_ciSup (f := fun B => |prob p B - prob r B|)
    ⟨1, by rintro _ ⟨B,rfl⟩; exact diff_le_one p r B⟩ A

theorem tv_range (p r : PMF R) : tv p r ∈ Icc (0:ℝ) 1 :=
  ⟨(abs_nonneg _).trans (diff_le_tv p r ∅), ciSup_le (diff_le_one p r)⟩

theorem tv_self (p : PMF R) : tv p p = 0 := by simp [tv]

theorem event_le_tv (p r : PMF R) (A : Set R) : prob p A ≤ prob r A + tv p r := by
  linarith [(le_abs_self _).trans (diff_le_tv p r A)]

theorem permutation_bound [Fintype R] [Nonempty R] (p : PMF Ω)
    (U Y : Ω → R) (σ : Equiv.Perm R) (h : ∀ ω ∈ p.support, Y ω = σ (U ω)) (A : Set R) :
    prob p (Y ⁻¹' A) ≤ prob (PMF.uniformOfFintype R) A +
      tv (p.map U) (PMF.uniformOfFintype R) := by
  have hu : prob (PMF.uniformOfFintype R) (σ ⁻¹' A) = prob (PMF.uniformOfFintype R) A := by
    rw [← prob_map, uniform_map_perm]
  refine le_trans ?_ ((event_le_tv (p.map U) (PMF.uniformOfFintype R) (σ ⁻¹' A)).trans_eq
    (congrArg (· + _) hu))
  rw [prob_map]
  exact prob_mono p fun ω hω => show σ (U ω) ∈ A from (h ω hω.2) ▸
    (show Y ω ∈ A from hω.1)

variable [Ring R] [Fintype R]

def penalty (p : PMF R) (w : R) : ℝ := by
  classical
  exact if IsUnit w then tv p (PMF.uniformOfFintype R) else 1

theorem penalty_range (p : PMF R) (w : R) : penalty p w ∈ Icc (0:ℝ) 1 := by
  unfold penalty
  split
  · exact tv_range _ _
  · exact ⟨zero_le_one,le_rfl⟩

theorem affine_bound (p : PMF Ω) (U Y : Ω → R) (a w : R)
    (h : ∀ ω ∈ p.support, Y ω = a + w * U ω) (A : Set R) :
    prob p (Y ⁻¹' A) ≤ prob (PMF.uniformOfFintype R) A + penalty (p.map U) w := by
  unfold penalty
  split
  next hw =>
    obtain ⟨w,rfl⟩ := hw
    exact permutation_bound p U Y ((Units.mulLeft w).trans (Equiv.addLeft a)) h A
  next => exact (prob_le_one _ _).trans (le_add_of_nonneg_left (prob_nonneg _ _))

theorem affine_average (p : PMF Ω) (Z : Ω → H) (U Y : Ω → R) (a w : H → R)
    (h : ∀ ω ∈ p.support, Y ω = a (Z ω) + w (Z ω) * U ω) (A : Set R) :
    prob p (Y ⁻¹' A) ≤ prob (PMF.uniformOfFintype R) A +
      avg (p.map Z) (fun z => penalty ((given p Z z).map U) (w z)) := by
  apply average_bound p Z _ (fun z => penalty_range _ _)
  intro z hz
  apply affine_bound (given p Z z) U Y (a z) (w z)
  intro ω hω
  rw [given_support p Z hz] at hω
  rw [h ω hω.2, show Z ω = z from hω.1]

/-- With uniform conditional inputs on unit fibers, only nonunits contribute. -/
theorem avg_penalty_uniform (p : PMF H) (u : H → PMF R) (w : H → R)
    (hu : ∀ z ∈ p.support, IsUnit (w z) → u z = PMF.uniformOfFintype R) :
    avg p (fun z => penalty (u z) (w z)) = prob p {z | ¬IsUnit (w z)} := by
  rw [← avg_indicator]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ p.support
  · by_cases h : IsUnit (w z)
    · simp [penalty, h, hu z hz h, tv_self]
    · simp [penalty, h]
  · simp [(p.apply_eq_zero_iff _).mpr hz]

end RSFBase.DiscreteLaw

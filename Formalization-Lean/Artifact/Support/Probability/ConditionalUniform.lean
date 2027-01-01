import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.Group.Units.Equiv

/-! # Conditional uniformity under an affine permutation

The event E represents the values held fixed. The identities below need only
hold on that event and no independence from the conditioning data is assumed.
-/

noncomputable section
namespace RSFBase

variable {Ω R : Type*}

/-- A permutation preserves the probability mass function of a finite uniform law. -/
theorem uniform_map_perm [Fintype R] [Nonempty R] (σ : Equiv.Perm R) :
    (PMF.uniformOfFintype R).map σ = PMF.uniformOfFintype R := by
  classical
  apply PMF.ext
  intro y
  rw [PMF.map_apply, tsum_eq_single (σ.symm y)]
  · simp [PMF.uniformOfFintype_apply]
  · intro x hx
    exact ite_eq_right (fun h => hx (σ.injective (h.symm.trans (σ.apply_symm_apply y).symm)))

/-- Under a conditional law, equality on the conditioning event suffices. -/
theorem filter_map_congr (μ : PMF Ω) (E : Set Ω) (hE : ∃ ω ∈ E, ω ∈ μ.support)
    {X Y : Ω → R} (h : ∀ ω ∈ E, X ω = Y ω) :
    (μ.filter E hE).map X = (μ.filter E hE).map Y := by
  classical
  apply PMF.ext
  intro y
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω => ?_
  by_cases hω : ω ∈ E
  · rw [h ω hω]
  · simp [PMF.filter_apply_eq_zero_of_notMem hE hω]

/-- A permutation need only agree with the output on the given event. -/
theorem conditional_uniform_perm [Fintype R] [Nonempty R]
    (μ : PMF Ω) (E : Set Ω) (hE : ∃ ω ∈ E, ω ∈ μ.support) (X Y : Ω → R)
    (hX : (μ.filter E hE).map X = PMF.uniformOfFintype R)
    (σ : Equiv.Perm R) (hY : ∀ ω ∈ E, Y ω = σ (X ω)) :
    (μ.filter E hE).map Y = PMF.uniformOfFintype R := by
  have h : (μ.filter E hE).map Y = (μ.filter E hE).map (σ ∘ X) :=
    filter_map_congr μ E hE hY
  rw [h, ← PMF.map_comp, hX, uniform_map_perm]

/-- Multiplication by a unit followed by a fixed translation is a permutation
also for rings with zero divisors. -/
theorem conditional_uniform_affine [Ring R] [Fintype R]
    (μ : PMF Ω) (E : Set Ω) (hE : ∃ ω ∈ E, ω ∈ μ.support) (X Y : Ω → R)
    (hX : (μ.filter E hE).map X = PMF.uniformOfFintype R)
    (a w : R) (hw : IsUnit w) (hY : ∀ ω ∈ E, Y ω = a + w * X ω) :
    (μ.filter E hE).map Y = PMF.uniformOfFintype R := by
  obtain ⟨w, rfl⟩ := hw
  exact conditional_uniform_perm μ E hE X Y hX
    ((Units.mulLeft w).trans (Equiv.addLeft a)) hY

/-- Translation by a component fixed under the conditioning. -/
theorem conditional_uniform_add [AddGroup R] [Fintype R]
    (μ : PMF Ω) (E : Set Ω) (hE : ∃ ω ∈ E, ω ∈ μ.support) (X c : Ω → R)
    (hX : (μ.filter E hE).map X = PMF.uniformOfFintype R)
    (a : R) (hc : ∀ ω ∈ E, c ω = a) :
    (μ.filter E hE).map (fun ω => c ω + X ω) = PMF.uniformOfFintype R :=
  conditional_uniform_perm μ E hE X _ hX (Equiv.addLeft a) fun ω hω => by
    rw [hc ω hω]
    rfl

end RSFBase

import Artifact.Article.Carry.UniformBasis
import Artifact.Support.NoiseAnalysis.GridComparison

/-! # Gaussian comparison at an integral carry threshold (n:prop:gauss)

All probabilities are at a fixed secret. The joint event includes validity,
so there is no conditioning on a possibly biased validity test.
-/

noncomputable section
namespace RSF.Carry
open RSFBase RSFBase.HomomorphicEncryption RSFBase.NoiseAnalysis
open UniformTail Matrix Real MeasureTheory ProbabilityTheory Module Set

variable {Ω I J R : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] [Fintype J] {q k m : ℕ} {d : ℝ} {X : I → Ω → ℝ}

def gaussianBound (q : ℕ) (b : J → I → ℝ) (d : ℝ) :=
  C * ∑ j with 0 < energy (b j),
    normalTail (√(12/energy (b j))*d - √(3*Fintype.card I)/q)

def bestBound (q : ℕ) (b : J → I → ℝ) (d : ℝ) :=
  min (expBound b d) (gaussianBound q b d)

theorem grid_gaussian (hq : 0 < q) (hi : iIndepFun X μ)
    (hu : ∀ i, GridLaw μ q (X i)) (b : J → I → ℝ) (hd : 0 < d) :
    μ.real ((fun ω i => X i ω) ⁻¹' crosses b d) ≤ gaussianBound q b d := by
  rw [gaussianBound, Finset.mul_sum]
  exact crosses_le hd _ fun _ hj => grid_abs_gaussian hq hi hu hj d

theorem grid_best (hq : 0 < q) (hi : iIndepFun X μ)
    (hu : ∀ i, GridLaw μ q (X i)) (b : J → I → ℝ) (hd : 0 < d) :
    μ.real ((fun ω i => X i ω) ⁻¹' crosses b d) ≤ bestBound q b d :=
  le_min (grid_exponential hq hi hu b hd) (grid_gaussian hq hi hu b hd)

variable [CommRing R] {h : k ≤ m} {B S : Basis (powersetCard (Fin m) k) ℤ R}

/-- On the same integral phase lift we get the minimum of the two estimates
on V, and the unconditional Gaussian bound for z at least k!. -/
theorem gaussian_carry (H : BasisArithmetic h B S) (hq : Odd q) (Q : ℕ)
    (s : R) (c : Ω → R × R) (h₀ : ∀ ω, BasisCentered B q (c ω).1)
    (hi : iIndepFun (fun i ω => normalized B q (c ω).2 i) μ)
    (hu : ∀ i, GridLaw μ q (fun ω => normalized B q (c ω).2 i)) :
    let b := rows (carryMatrix B S s)
    ∃ u : Ω → R, (∀ ω, phase s (c ω) = decrypt B q s (c ω) + (q:R)*u ω) ∧
      ∀ z, margin k < z →
        μ.real (valid B S q Q s c ∩ large (fun ω => S.equivFun (u ω)) z) ≤
          bestBound q b (threshold z (margin k)) ∧
        ((k.factorial:ℝ) ≤ z →
          μ.real (large (fun ω => S.equivFun (u ω)) z) ≤
            gaussianBound q b (threshold z k.factorial)) := by
  intro b
  obtain ⟨u,he,hr,hr'⟩ := both_residuals H hq Q s c h₀
  refine ⟨u,he,fun z hz => ⟨?_,fun hz' => ?_⟩⟩
  · exact (measureReal_mono (large_subset hr z)).trans
      (grid_best hq.pos hi hu b ((sub_pos.mpr hz).trans (threshold_gt _ _)))
  · rw [← Set.univ_inter (large _ _)]
    exact (measureReal_mono (large_subset hr' z)).trans
      (grid_gaussian hq.pos hi hu b ((sub_nonneg.mpr hz').trans_lt (threshold_gt _ _)))

end RSF.Carry

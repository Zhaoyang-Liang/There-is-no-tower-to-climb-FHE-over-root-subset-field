import Artifact.Support.NoiseAnalysis.MomentSum

/-! # Low-degree tests of a vector with limited joint uniformity

Only coordinates used by one monomial must be jointly uniform.
The original probability space need not be discrete.
-/

noncomputable section
namespace RSFBase.NoiseAnalysis
open MeasureTheory ProbabilityTheory Matrix

variable {I Ω : Type*} {q : ℕ} [NeZero q] [MeasurableSpace Ω] {μ : Measure Ω}
    {n r : ℕ}

abbrev uniformReference (I : Type*) [Fintype I] (q : ℕ) [NeZero q] :=
  Measure.pi (fun _ : I => (PMF.uniformOfFintype (Fin q)).toMeasure)

def LimitedUniform (μ : Measure Ω) (r : ℕ) (Y : Ω → I → Fin q) : Prop :=
  ∀ s : Finset I, s.card ≤ r → MeasurePreserving
    (fun ω (i : s) => Y ω i.val) μ (uniformReference s q)

variable [Fintype I] {Y : Ω → I → Fin q}

theorem reference_uniform (r : ℕ) :
    LimitedUniform (uniformReference I q) r id := by
  intro s _
  have hi : iIndepFun (fun i (x : I → Fin q) => x i) (uniformReference I q) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hs := hi.precomp (Subtype.val_injective (p := (· ∈ s)))
  refine ⟨measurable_of_finite _, ?_⟩
  have he (i : s) : (uniformReference I q).map (fun x => x i.val) =
      (PMF.uniformOfFintype (Fin q)).toMeasure := (measurePreserving_eval _ i.val).map_eq
  exact (hs.map_fun_eq_pi_map (fun _ => (measurable_of_finite _).aemeasurable)).trans
    (by simp_rw [he])

private theorem integral_preserved {Δ Γ : Type*} [MeasurableSpace Δ] [MeasurableSpace Γ]
    {ρ : Measure Δ} {ν : Measure Γ} {F : Δ → Γ} {g : Γ → ℝ}
    (hF : MeasurePreserving F ρ ν) (hg : Measurable g) :
    (∫ x, g (F x) ∂ρ) = ∫ y, g y ∂ν := by
  rw [← integral_map hF.measurable.aemeasurable hg.aestronglyMeasurable, hF.map_eq]

theorem LimitedUniform.monomial (hu : LimitedUniform μ r Y) (hn : n ≤ r)
    (p : Fin n → I) (f : I → Fin q → ℝ) :
    Integrable (fun ω => ∏ j, f (p j) (Y ω (p j))) μ ∧
    (∫ ω, ∏ j, f (p j) (Y ω (p j)) ∂μ) =
      ∫ x, ∏ j, f (p j) (x (p j)) ∂uniformReference I q := by
  classical
  let s := Finset.univ.image p
  have hs : s.card ≤ r :=
    Finset.card_image_le.trans (by simpa using hn)
  let u : Fin n → s := fun j => ⟨p j, Finset.mem_image_of_mem p (Finset.mem_univ j)⟩
  let g : (s → Fin q) → ℝ := fun x => ∏ j, f (p j) (x (u j))
  have hg : Measurable g := measurable_of_finite _
  have h := hu s hs
  have h' := reference_uniform (I := I) (q := q) r s hs
  refine ⟨(h.integrable_comp hg.aestronglyMeasurable).mpr Integrable.of_finite, ?_⟩
  exact (integral_preserved h hg).trans (integral_preserved h' hg).symm

theorem LimitedUniform.sum_pow (hu : LimitedUniform μ r Y) (hn : n ≤ r)
    (f : I → Fin q → ℝ) :
    Integrable (fun ω => (∑ i, f i (Y ω i))^n) μ ∧
    (∫ ω, (∑ i, f i (Y ω i))^n ∂μ) =
      ∫ x, (∑ i, f i (x i))^n ∂uniformReference I q := by
  classical
  simp_rw [Fintype.sum_pow]
  refine ⟨integrable_finsetSum _ (fun p _ => (hu.monomial hn p f).1), ?_⟩
  rw [integral_finsetSum _ (fun p _ => (hu.monomial hn p f).1),
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact Finset.sum_congr rfl fun p _ => (hu.monomial hn p f).2

theorem LimitedUniform.dot_moment (hu : LimitedUniform μ (2*r) Y) (hn : n ≤ r)
    (b : I → ℝ) :
    Integrable (fun ω => (b ⬝ᵥ fun i => midpoint (Y ω i))^(2*n)) μ ∧
    (∫ ω, (b ⬝ᵥ fun i => midpoint (Y ω i))^(2*n) ∂μ) ≤
      evenMajorant ((∑ i, b i^2)/12) n := by
  classical
  have hy : MeasurePreserving id (uniformReference I q)
      (PMF.uniformOfFintype (I → Fin q)).toMeasure := by
    rw [uniform_product]; exact MeasurePreserving.id _
  obtain ⟨hi,hg⟩ := uniform_vector hy
  obtain ⟨ha,he⟩ := hu.sum_pow (show 2*n ≤ 2*r by omega) (fun i z => b i * midpoint z)
  exact ⟨ha, he.trans_le (grid_dot_moments (NeZero.pos q) hi hg b n)⟩

end RSFBase.NoiseAnalysis

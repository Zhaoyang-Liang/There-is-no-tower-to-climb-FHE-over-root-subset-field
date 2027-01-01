import Artifact.Support.NoiseAnalysis.GridLaw
import Artifact.Support.HomomorphicEncryption.ResidueRounding

/-! # Uniform residuals of a rescaled pair (n:prop:uniform)

Rows refer to one fixed slot. All laws are taken at the fixed key.
No independence is needed between the inputs and other noise terms.
-/

noncomputable section
namespace RSF
open MeasureTheory ProbabilityTheory RSFBase RSFBase.NoiseAnalysis
open RSFBase.HomomorphicEncryption

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

def roundingResidual (p : ℕ) (z : ℤ) : ℝ :=
  (roundTiesToEven ((z:ℝ)/p) : ℝ) - (z:ℝ)/p

/-- Label the classes in increasing order of their centered representatives. -/
theorem normalized_class (hp : Odd p) {z : ℤ} {i : Fin p}
    (hz : (i.val : ℤ) - (↑(p/2) : ℤ) ≡ z [ZMOD (p:ℤ)]) :
    (RSFBase.centered p z : ℝ) / p = RSFBase.midpoint i := by
  have he : RSFBase.centered p z = (i.val : ℤ) - (↑(p/2) : ℤ) := by
    refine (centered_eq_iff hp).mpr ⟨?_, hz⟩
    unfold IsCentered
    obtain ⟨n, hn⟩ := hp
    rw [abs_eq_max_neg]
    omega
  have hh : (↑(p/2) : ℝ) * 2 + 1 = p := by
    obtain ⟨n, hn⟩ := hp
    exact_mod_cast (show p/2 * 2 + 1 = p by omega)
  rw [he, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, RSFBase.midpoint]
  congr 1
  linarith

theorem roundingResidual_eq (hp : Odd p) {z : ℤ} {i : Fin p}
    (hz : (i.val : ℤ) - (↑(p/2) : ℤ) ≡ z [ZMOD (p:ℤ)]) :
    roundingResidual p z = -RSFBase.midpoint i := by
  have he := round_scaled_eq_bdiv (by decide : 0 < 1) hp z
  have hd := scaled_sub_bdiv (by decide : 0 < 1) hp z
  simp only [one_mul, Nat.cast_one, normalized_class hp hz] at he hd
  rw [roundingResidual, he, ← hd]
  ring

theorem roundingResidual_one (z : ℤ) : roundingResidual 1 z = 0 := by
  have h := roundingResidual_eq (p := 1) (i := 0) (z := z) (by decide) (by
    simp [Int.ModEq])
  simpa [RSFBase.midpoint] using h

variable [Fintype I]

def rescaleRow (a : I → ℂ) (s : ℂ) (j : Fin 2 × I) : ℂ :=
  if j.1 = 0 then a j.2 else s * a j.2

theorem rescaleRow_norm (a : I → ℂ) (s : ℂ) :
    ∑ j, ‖rescaleRow a s j‖^2 = (∑ i, ‖a i‖^2) * (1 + ‖s‖^2) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, rescaleRow, mul_pow,
    ← Finset.mul_sum]
  ring

theorem rescaleRow_apply (a : I → ℂ) (s : ℂ) (x : Fin 2 × I → ℝ) :
    project (rescaleRow a s) x =
      project a (fun i => x (0,i)) + s * project a (fun i => x (1,i)) := by
  simp [project, Fintype.sum_prod_type, Fin.sum_univ_two, rescaleRow, Finset.mul_sum, mul_assoc]

def rescaleSlot (a : I → ℂ) (s : ℂ) (p : ℕ) (z : Fin 2 × I → Ω → ℤ) (ω : Ω) : ℂ :=
  project a (fun i => roundingResidual p (z (0,i) ω)) +
    s * project a (fun i => roundingResidual p (z (1,i) ω))

/-- Exact second moment and exponential tail, with independent uniform
residue labels of the actual integer coefficients. -/
theorem uniform_rescale [IsProbabilityMeasure μ] (hp : Odd p)
    {Y : Fin 2 × I → Ω → Fin p} (hi : iIndepFun Y μ)
    (hm : ∀ j i, MeasurableSet {ω | Y j ω = i})
    (hu : ∀ j i, μ.real {ω | Y j ω = i} = 1 / (p:ℝ))
    (z : Fin 2 × I → Ω → ℤ)
    (hz : ∀ j ω, ((Y j ω).val : ℤ) - (↑(p/2) : ℤ) ≡ z j ω [ZMOD (p:ℤ)])
    (a : I → ℂ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    let B := (∑ i, ‖a i‖^2) * (1 + ‖s‖^2)
    (∫ ω, ‖rescaleSlot a s p z ω‖^2 ∂μ) = (1 - 1/(p:ℝ)^2)/12 * B ∧
    μ.real {ω | t < ‖rescaleSlot a s p z ω‖} ≤
      4 * Real.exp (-6*t^2 / ((1 - 1/(p:ℝ)^2) * B)) := by
  intro B
  let X := fun j ω => -RSFBase.midpoint (Y j ω)
  have hX : iIndepFun X μ :=
    hi.comp (fun _ i => -RSFBase.midpoint i) (fun _ => measurable_of_finite _)
  have hg (j) : GridLaw μ p (X j) := (GridLaw.of_uniform (hm j) (hu j)).neg
  have he (ω : Ω) : rescaleSlot a s p z ω = project (rescaleRow a s) (fun j => X j ω) := by
    simp only [rescaleSlot, rescaleRow_apply, roundingResidual_eq hp (hz _ _), X]
  simp_rw [he]
  have h₂ := grid_project_second hp.pos hX hg (rescaleRow a s)
  have hₜ := (grid_isotropic hp.pos hX hg le_rfl).complex_tail
    (gridVariance_nonneg hp.pos) (rescaleRow a s) ht.le
  rw [rescaleRow_norm] at h₂ hₜ
  refine ⟨h₂, hₜ.trans ?_⟩
  change gaussianTail 4 (gridVariance p * B) t ≤ _
  unfold gaussianTail
  split
  · positivity
  · unfold gridVariance
    apply le_of_eq
    congr 2
    rw [show 2*((1-1/(p:ℝ)^2)/12*B) = (1-1/(p:ℝ)^2)*B / 6 by ring,
      div_div_eq_mul_div]
    ring

end RSF

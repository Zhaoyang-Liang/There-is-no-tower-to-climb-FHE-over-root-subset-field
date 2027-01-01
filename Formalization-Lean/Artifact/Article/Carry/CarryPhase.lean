import Artifact.Article.Carry.CarryRows
import Artifact.Article.Carry.CarryBounds

/-! # From an integral phase lift to the two residual radii and the wrap test -/

noncomputable section
namespace RSF.Carry
open RSFBase RSFBase.HomomorphicEncryption RSFBase.NoiseAnalysis
open Matrix Module Set MeasureTheory ProbabilityTheory

variable {I R Ω : Type*} [CommRing R] [Fintype I] [DecidableEq I] {q Q k m : ℕ}

def rows (L : Matrix I I ℤ) (i j : I) : ℝ := L i j
def normalized (B : Basis I ℤ R) (q : ℕ) (x : R) (i : I) : ℝ := (B.repr x i:ℝ)/q

omit [DecidableEq I] in
theorem rows_apply (B : Basis I ℤ R) (q : ℕ) (x : R) (L : Matrix I I ℤ) (i : I) :
    rows L i ⬝ᵥ normalized B q x = ((L *ᵥ B.repr x) i:ℝ) / q := by
  simp only [rows, normalized, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div,
    mul_div_assoc]

def valid (B S : Basis I ℤ R) (q Q : ℕ) (s : R) (c : Ω → R × R) : Set Ω :=
  {ω | ‖(B.repr (c ω).1 : I → ℤ) + Algebra.leftMulMatrix B s *ᵥ B.repr (c ω).2‖ < (Q:ℝ)/2 ∧
    ‖normalized S q (decrypt B q s (c ω))‖ ≤ 1/8}

theorem phase_rows (B S : Basis I ℤ R) (hq : 0 < q) (s : R) (c : Ω → R × R) :
    ∃ u : Ω → R, (∀ ω, phase s (c ω) = decrypt B q s (c ω) + (q:R) * u ω) ∧
    ∀ ω i, (S.repr (u ω) i : ℝ) -
      rows (carryMatrix B S s) i ⬝ᵥ normalized B q (c ω).2 =
      normalized S q (c ω).1 i - normalized S q (decrypt B q s (c ω)) i := by
  choose u hu hv using fun ω => entryPhase_overflow B S hq s (c ω)
  refine ⟨u, hu, fun ω i => ?_⟩
  have he := congrFun (hv ω) i
  simp only [normalizedPhase, mulVec_add, Basis.toMatrix_mulVec_repr B S, Pi.add_apply,
    mulVec_mulVec, Int.cast_add, Int.cast_natCast, add_div] at he
  rw [rows_apply]
  simp only [carryMatrix, normalized]
  linarith

variable {h : k ≤ m} {B S : Basis (powersetCard (Fin m) k) ℤ R}

theorem centered_schur (H : BasisArithmetic h B S) (hq : 0 < q)
    {x : R} (hx : BasisCentered B q x) (i : powersetCard (Fin m) k) :
    |normalized S q x i| ≤ (k.factorial:ℝ)/2 := by
  have h₁ := (BasisCentered.iff_norm_lt B hq x).mp hx
  have h₂ := (norm_le_pi_norm (S.equivFun x) i).trans
    ((norm_change_le_factorial h _ _ (H.conversion x)).trans
      (mul_le_mul_of_nonneg_left h₁.le (by positivity)))
  rw [Basis.equivFun_apply, Int.norm_eq_abs] at h₂
  rw [normalized, abs_div, abs_of_pos (Nat.cast_pos.mpr hq : 0 < (q:ℝ)), div_le_iff₀
    (by positivity : 0 < (q:ℝ))]
  linarith

def margin (k : ℕ) : ℝ := (k.factorial:ℝ)/2 + 1/8

theorem both_residuals (H : BasisArithmetic h B S) (hq : Odd q)
    (Q : ℕ) (s : R) (c : Ω → R × R) (h₀ : ∀ ω, BasisCentered B q (c ω).1) :
    let b := rows (carryMatrix B S s)
    let X := fun ω => normalized B q (c ω).2
    ∃ u : Ω → R, (∀ ω, phase s (c ω) = decrypt B q s (c ω) + (q:R) * u ω) ∧
      residualBound (valid B S q Q s c) (fun ω => S.equivFun (u ω)) b X (margin k) ∧
      residualBound Set.univ (fun ω => S.equivFun (u ω)) b X k.factorial := by
  intro b X
  obtain ⟨u,hu,he⟩ := phase_rows B S hq.pos s c
  refine ⟨u,hu,?_,?_⟩
  · intro ω hω i
    simp only [Basis.equivFun_apply, b, X, he]
    refine (abs_sub _ _).trans (add_le_add (centered_schur H hq.pos (h₀ ω) _) ?_)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans hω.2
  · intro ω _ i
    simp only [Basis.equivFun_apply, b, X, he]
    have hv := centered_schur H hq.pos (x := decrypt B q s (c ω))
      (basisCenter_bound B hq _) i
    exact (abs_sub _ _).trans ((add_le_add (centered_schur H hq.pos (h₀ ω) _) hv).trans
      (by linarith))

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem wrap_bound (B : Basis I ℤ R) (hq : 0 < q) (hQ : q < Q)
    (s : R) (c : Ω → R × R) (h₀ : ∀ ω, BasisCentered B q (c ω).1)
    (hi : iIndepFun (fun i ω => normalized B q (c ω).2 i) μ)
    (hu : ∀ i, GridLaw μ q (fun ω => normalized B q (c ω).2 i)) :
    let L := Algebra.leftMulMatrix B s
    μ.real {ω | (Q:ℝ)/2 ≤ ‖(B.repr (c ω).1 : I → ℤ) + L *ᵥ B.repr (c ω).2‖} ≤
      expBound (rows L) (((Q:ℝ)/q-1)/2) := by
  intro L
  have hq' : 0 < (q:ℝ) := by positivity
  have hQ' : (q:ℝ) < Q := by exact_mod_cast hQ
  have hd : 0 < ((Q:ℝ)/q-1)/2 := by
    have := (one_lt_div hq').mpr hQ'
    linarith
  refine (measureReal_mono ?_).trans (grid_exponential hq hi hu (rows L) hd)
  intro ω hω
  by_contra hn
  simp only [Set.mem_ofPred_eq] at hω
  apply not_lt_of_ge hω
  refine (pi_norm_lt_iff (show 0 < (Q:ℝ)/2 by linarith)).mpr (fun i => ?_)
  have ht : |rows L i ⬝ᵥ normalized B q (c ω).2| < ((Q:ℝ)/q-1)/2 :=
    lt_of_not_ge (fun he => hn ⟨i,he⟩)
  rw [rows_apply, abs_div, abs_of_pos hq'] at ht
  field_simp at ht
  have h₁ := (norm_le_pi_norm _ i).trans_lt ((BasisCentered.iff_norm_lt B hq _).mp (h₀ ω))
  rw [Basis.equivFun_apply, Int.norm_eq_abs] at h₁
  rw [Pi.add_apply, Int.norm_eq_abs, Int.cast_add]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- The complete exponential estimate, at a fixed s. The distribution is
required only for the second component. -/
theorem integral_carry (H : BasisArithmetic h B S) (hq : Odd q) (Q : ℕ)
    (s : R) (c : Ω → R × R) (h₀ : ∀ ω, BasisCentered B q (c ω).1)
    (hi : iIndepFun (fun i ω => normalized B q (c ω).2 i) μ)
    (hu : ∀ i, GridLaw μ q (fun ω => normalized B q (c ω).2 i)) :
    ∃ u : Ω → R, (∀ ω, phase s (c ω) = decrypt B q s (c ω) + (q:R)*u ω) ∧
      ∀ z, 0 < threshold z (margin k) →
        μ.real (valid B S q Q s c ∩ large (fun ω => S.equivFun (u ω)) z) ≤
          expBound (rows (carryMatrix B S s)) (threshold z (margin k)) := by
  obtain ⟨u,hu',hr,_⟩ := both_residuals H hq Q s c h₀
  exact ⟨u,hu',fun _ hd => exponential hq.pos hi hu hr hd⟩

theorem ternary_budget (H : BasisArithmetic h B S) (hm : 2 ≤ m) (s : R)
    {w z δ : ℝ} (hw : ∑ i, (B.equivFun s i : ℝ)^2 = w)
    (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hz : margin k + carryFactor k * √(w * Real.log (2 * Fintype.card
      (powersetCard (Fin m) k) / δ) / 6) ≤ z) :
    expBound (rows (carryMatrix B S s)) (threshold z (margin k)) ≤ δ := by
  subst w
  exact expBound_budget (by unfold carryFactor; positivity) (by positivity) hδ h₁
    (H.carry_energy hm s) hz

end RSF.Carry

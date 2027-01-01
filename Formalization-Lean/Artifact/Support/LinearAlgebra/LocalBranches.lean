import Artifact.Support.LinearAlgebra.LocalDepth

/-! # Exact realization of linear maps by local branches

A pair of nonreal slots is split using the two phases (1+i)/2 and (1-i)/2.
The same construction on a fixed point is simply the real coordinate mask.
There is one branch for each label, with a common sequence of local layers.
-/

noncomputable section
namespace RSFBase
open Matrix
open scoped ComplexConjugate

variable {ι : Type*} {c : Equiv.Perm ι} {d : ι → ι → ℕ}
    {A B : Matrix ι ι ℂ} {r : ℕ}

/-- Half the sum of one and i, chosen so paired masks are invertible. -/
def orbitPhase : ℂ := ⟨1 / 2, 1 / 2⟩

private theorem phase_recover (a b : ℂ) :
    (a * orbitPhase + b * conj orbitPhase) * conj orbitPhase +
      (b * orbitPhase + a * conj orbitPhase) * orbitPhase = a := by
  apply Complex.ext <;> simp [orbitPhase] <;> ring

variable [DecidableEq ι]

/-- One conjugation-compatible input mask per label. -/
def orbitInput (c : Equiv.Perm ι) (j t : ι) : ℂ :=
  (if t = j then orbitPhase else 0) + (if t = c j then conj orbitPhase else 0)

theorem orbitInput_conj (hc : Function.Involutive c) (j : ι) :
    ConjVector c (orbitInput c j) := by
  intro t
  have he : c t = j ↔ t = c j := by rw [← c.injective.eq_iff (a := t) (b := c j), hc j]
  simp only [orbitInput, map_add, apply_ite (starRingEnd ℂ), map_zero,
    starRingEnd_self_apply, he, c.injective.eq_iff]
  exact add_comm _ _

theorem orbitInput_ne_zero_iff (c : Equiv.Perm ι) (j t : ι) :
    orbitInput c j t ≠ 0 ↔ t = j ∨ t = c j := by
  unfold orbitInput
  split_ifs <;> norm_num [orbitPhase, Complex.ext_iff] <;> tauto

theorem orbitInput_fixed {j : ι} (hj : c j = j) (t : ι) :
    orbitInput c j t = if t = j then 1 else 0 := by
  by_cases h : t = j <;> norm_num [orbitInput, hj, h, orbitPhase, Complex.ext_iff]

variable [Fintype ι]

/-- Exactly one source branch for a fixed label, and two for a conjugate pair. -/
theorem card_orbitInput_sources (hc : Function.Involutive c) (t : ι) :
    (Finset.univ.filter (fun j => orbitInput c j t ≠ 0)).card =
      if c t = t then 1 else 2 := by
  have he : Finset.univ.filter (fun j => orbitInput c j t ≠ 0) = {t, c t} := by
    ext j
    have ht : t = c j ↔ j = c t := by rw [← c.injective.eq_iff (a := j) (b := c t), hc t, eq_comm]
    simp [orbitInput_ne_zero_iff, ht, eq_comm (a := t) (b := j)]
  rw [he]
  split
  · rename_i h
    simp [h]
  · exact Finset.card_pair (Ne.symm ‹_›)

private theorem mulVec_orbitInput (A : Matrix ι ι ℂ) (c : Equiv.Perm ι) (i j : ι) :
    (A *ᵥ orbitInput c j) i = A i j * orbitPhase + A i (c j) * conj orbitPhase := by
  simp [mulVec, dotProduct, orbitInput, mul_add, mul_ite, Finset.sum_add_distrib]

theorem recover_column_on_conjVectors (hc : Function.Involutive c) (A : Matrix ι ι ℂ)
    (i j : ι) :
    (A *ᵥ orbitInput c j) i * conj orbitPhase +
      (A *ᵥ orbitInput c (c j)) i * orbitPhase = A i j := by
  rw [mulVec_orbitInput, mulVec_orbitInput, hc j, phase_recover]

/-- Agreement on H determines the ambient complex matrix, including columns
which are paired by conjugation. -/
theorem matrix_eq_of_mulVec_eq_on_conjVectors (hc : Function.Involutive c)
    (h : ∀ x, ConjVector c x → A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j : 1
  rw [← recover_column_on_conjVectors hc A i j, h _ (orbitInput_conj hc j),
    h _ (orbitInput_conj hc (c j)), recover_column_on_conjVectors hc B i j]

theorem LocalProgram.zero (c : Equiv.Perm ι) (d : ι → ι → ℕ) (r : ℕ) :
    LocalProgram c d r 0 := by
  have hz : ConjVector c (fun _ => 0) := fun _ => map_zero _
  simpa only [Matrix.diagonal_zero, zero_mul] using
    (MatrixProgram.diag _ hz (MatrixProgram.input (L := ConjMatrix c) (d := d))).mono
      (Nat.zero_le r)

theorem LocalProgram.sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (h : ∀ j ∈ s, LocalProgram c d r (f j)) : LocalProgram c d r (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact LocalProgram.zero _ _ _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact MatrixProgram.add (h _ (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A one-step move or a stay, counted with weight one. -/
def walkStep (d : ι → ι → ℕ) : Matrix ι ι ℕ :=
  Matrix.of fun i j => if d i j ≤ 1 then 1 else 0

/-- Count length-r walks, allowing stays. Cast after counting to avoid
cancellation in the path sum. -/
def walkMatrix (d : ι → ι → ℕ) (r : ℕ) : Matrix ι ι ℂ :=
  (walkStep d ^ r).map (Nat.castRingHom ℂ)

omit [DecidableEq ι] [Fintype ι] in
private theorem walkStep_compatible (hg : LocalGeometry c d) :
    ConjMatrix c ((walkStep d).map (Nat.castRingHom ℂ)) := by
  intro i j
  simp [walkStep, Matrix.map_apply, hg.invariant]

omit [DecidableEq ι] [Fintype ι] in
private theorem walkStep_radius (d : ι → ι → ℕ) :
    MatrixRadiusLE d 1 ((walkStep d).map (Nat.castRingHom ℂ)) := by
  intro i j h
  by_contra he
  simp [walkStep, Matrix.map_apply, he] at h

theorem walkMatrix_mul_program (hg : LocalGeometry c d) (p : LocalProgram c d 0 A)
    (r : ℕ) : LocalProgram c d r (walkMatrix d r * A) := by
  induction r with
  | zero =>
    rw [walkMatrix, pow_zero, Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    exact p
  | succ r ih =>
    rw [walkMatrix, pow_succ', Matrix.map_mul, Matrix.mul_assoc]
    exact MatrixProgram.step _ (walkStep_compatible hg) (walkStep_radius d) ih

theorem walkMatrix_program (hg : LocalGeometry c d) (r : ℕ) :
    LocalProgram c d r (walkMatrix d r) := by
  simpa only [mul_one] using walkMatrix_mul_program hg MatrixProgram.input r

private theorem walkStep_pow_pos (hg : LocalGeometry c d) (r : ℕ)
    (i j : ι) (hij : d i j ≤ r) : 0 < (walkStep d ^ r) i j := by
  induction r generalizing i with
  | zero =>
    have he := (hg.zero i j).mp (Nat.eq_zero_of_le_zero hij)
    simp [he]
  | succ r ih =>
    obtain ⟨l, hil, hlj⟩ : ∃ l, d i l ≤ 1 ∧ d l j ≤ r := by
      by_cases h : d i j = 0
      · exact ⟨i, ((hg.zero i i).mpr rfl).le.trans (Nat.zero_le 1), h.le.trans (Nat.zero_le _)⟩
      · obtain ⟨l, hl, hj⟩ := hg.step i j (Nat.pos_of_ne_zero h)
        exact ⟨l, hl, by omega⟩
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨l, Finset.mem_univ _, Nat.mul_pos ?_ (ih l hlj)⟩
    simp [walkStep, hil]

theorem walkMatrix_ne_zero_iff (hg : LocalGeometry c d) (r : ℕ) (i j : ι) :
    walkMatrix d r i j ≠ 0 ↔ d i j ≤ r := by
  refine ⟨(walkMatrix_program hg r).radius hg i j, fun h => ?_⟩
  exact Nat.cast_ne_zero.mpr (walkStep_pow_pos hg r i j h).ne'

/-- Compensate for the walk counts, then undo the two input phases.
Division at a missing edge is harmless since the target vanishes there. -/
def orbitWeight (c : Equiv.Perm ι) (P A : Matrix ι ι ℂ) (j i : ι) : ℂ :=
  A i (c j) / P i (c j) * orbitPhase + A i j / P i j * conj orbitPhase

omit [Fintype ι] [DecidableEq ι] in
theorem orbitWeight_conj (hc : Function.Involutive c) {P : Matrix ι ι ℂ}
    (hP : ConjMatrix c P) (hA : ConjMatrix c A) (j : ι) :
    ConjVector c (orbitWeight c P A j) := by
  intro i
  unfold ConjMatrix at hP hA
  simp only [orbitWeight, map_add, map_mul, map_div₀, hA, hP, hc j, starRingEnd_self_apply]
  exact add_comm _ _

/-- Input masking, common propagation, and a final diagonal weighting. -/
def orbitBranch (c : Equiv.Perm ι) (P A : Matrix ι ι ℂ) (j : ι) : Matrix ι ι ℂ :=
  diagonal (orbitWeight c P A j) * (P * diagonal (orbitInput c j))

theorem sum_orbitBranch (hc : Function.Involutive c) {P : Matrix ι ι ℂ}
    (hs : ∀ i t, A i t ≠ 0 → P i t ≠ 0) : (∑ j, orbitBranch c P A j) = A := by
  ext i t : 1
  have he (j : ι) : t = c j ↔ j = c t := by
    rw [← c.injective.eq_iff (a := j) (b := c t), hc t, eq_comm]
  simp only [Matrix.sum_apply, orbitBranch, Matrix.diagonal_mul, Matrix.mul_diagonal,
    orbitInput, he, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show orbitWeight c P A t i * (P i t * orbitPhase) +
      orbitWeight c P A (c t) i * (P i t * conj orbitPhase) =
      P i t * (orbitWeight c P A (c t) i * conj orbitPhase +
        orbitWeight c P A t i * orbitPhase) by ring]
  simp only [orbitWeight, hc t, phase_recover]
  by_cases ha : A i t = 0
  · simp [ha]
  · exact mul_div_cancel₀ _ (hs i t ha)

theorem orbitBranch_program (hg : LocalGeometry c d) (hA : ConjMatrix c A) (r : ℕ) (j : ι) :
    LocalProgram c d r (orbitBranch c (walkMatrix d r) A j) := by
  have hmask : LocalProgram c d 0 (diagonal (orbitInput c j)) := by
    simpa only [mul_one] using MatrixProgram.diag _ (orbitInput_conj hg.involutive j)
      (MatrixProgram.input (L := ConjMatrix c) (d := d))
  exact MatrixProgram.diag _ (orbitWeight_conj hg.involutive
    (LocalProgram.compatible (walkMatrix_program hg r)) hA j) (walkMatrix_mul_program hg hmask r)

/-- The same local propagation matrix is used in every branch. The source
counts are exactly one for real labels and two for a conjugate pair. -/
theorem local_branch_realization (hg : LocalGeometry c d) (hA : ConjMatrix c A)
    (hs : MatrixRadiusLE d r A) :
    (∑ j, orbitBranch c (walkMatrix d r) A j) = A ∧
    (∀ j, LocalProgram c d r (orbitBranch c (walkMatrix d r) A j)) ∧
    ∀ t, (Finset.univ.filter (fun j => orbitInput c j t ≠ 0)).card =
      if c t = t then 1 else 2 := by
  refine ⟨sum_orbitBranch hg.involutive ?_, orbitBranch_program hg hA r,
    card_orbitInput_sources hg.involutive⟩
  exact fun i j ha => (walkMatrix_ne_zero_iff hg r i j).mpr (hs i j ha)

/-- Passing to the real form does not create extra realizations. -/
theorem LinearDepthLE.toProgram (h : LinearDepthLE c d r A) (hc : Function.Involutive c) :
    LocalProgram c d r A := by
  obtain ⟨B, p, he⟩ := h
  rwa [← matrix_eq_of_mulVec_eq_on_conjVectors hc he]

theorem LinearDepthLE.radius (h : LinearDepthLE c d r A) (hg : LocalGeometry c d) :
    MatrixRadiusLE d r A :=
  (h.toProgram hg.involutive).radius hg

theorem localProgram_iff (hg : LocalGeometry c d) (hA : ConjMatrix c A) :
    LocalProgram c d r A ↔ MatrixRadiusLE d r A := by
  refine ⟨fun p => p.radius hg, fun hs => ?_⟩
  obtain ⟨he, hp, _⟩ := local_branch_realization hg hA hs
  exact he ▸ LocalProgram.sum Finset.univ _ (fun j _ => hp j)

/-- A compatible matrix acts on H at depth r exactly when its support has
radius at most r. -/
theorem linearDepthLE_iff (hg : LocalGeometry c d) (hA : ConjMatrix c A) :
    LinearDepthLE c d r A ↔ MatrixRadiusLE d r A :=
  ⟨fun h => h.radius hg, fun hs => LocalProgram.realizes ((localProgram_iff hg hA).mpr hs)⟩

theorem linearDepth_minimum (hg : LocalGeometry c d) (hA : ConjMatrix c A) :
    IsLeast {r | LinearDepthLE c d r A} (matrixRadius d A) := by
  refine ⟨(linearDepthLE_iff hg hA).mpr (matrixRadius_le_iff.mp le_rfl), ?_⟩
  exact fun _ hr => matrixRadius_le_iff.mpr (LinearDepthLE.radius hr hg)

theorem linearDepth_zero (c : Equiv.Perm ι) (d : ι → ι → ℕ) :
    IsLeast {r | LinearDepthLE c d r 0} 0 :=
  ⟨LocalProgram.realizes (LocalProgram.zero c d 0), fun _ _ => Nat.zero_le _⟩

end RSFBase

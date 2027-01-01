import Artifact.Support.LinearAlgebra.SlotSubspace
import Artifact.Support.LinearAlgebra.LocalBranches

/-! # Depth criteria for conjugation and arbitrary real-linear slot maps -/

noncomputable section
namespace RSFBase

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {c : Equiv.Perm ι} {d : ι → ι → ℕ}

/-- Slots outside the selected representatives may have arbitrary outputs. -/
def SlotMapDepthLE (c : Equiv.Perm ι) (d : ι → ι → ℕ) (r : ℕ) (D : Set ι)
    (F : selectedSlots c D →ₗ[ℝ] selectedSlots c D) : Prop :=
  ∃ B, LocalProgram c d r B ∧ ∀ x : selectedSlots c D, ∀ i ∈ D, (B *ᵥ x.val) i = (F x).val i

/-- Simultaneously conjugate each selected slot. -/
def SlotConjugationDepthLE (c : Equiv.Perm ι) (d : ι → ι → ℕ) (r : ℕ) (D : Set ι) : Prop :=
  ∃ B, LocalProgram c d r B ∧ ∀ x : selectedSlots c D, ∀ i ∈ D, (B *ᵥ x.val) i = conj (x.val i)

omit [Fintype ι] in
theorem orbitInput_mem_selectedSlots (hc : Function.Involutive c) (D : Set ι)
    {j : ι} (hj : j ∈ D ∪ c '' D) : orbitInput c j ∈ selectedSlots c D := by
  refine ⟨orbitInput_conj hc j, fun i hi => ?_⟩
  by_contra h
  rcases (orbitInput_ne_zero_iff c j i).mp h with rfl | rfl
  · exact hi hj
  · exact hi ((mem_active_conj_iff hc D j).mpr hj)

/-- Testing only the selected inputs and reading only the selected outputs
still determines every entry with both labels in the completed selection. -/
theorem selected_matrix_entry_eq (hc : Function.Involutive c) (D : Set ι)
    {A B : Matrix ι ι ℂ} (hA : ConjMatrix c A) (hB : ConjMatrix c B)
    (he : ∀ x : selectedSlots c D, ∀ i ∈ D, (A *ᵥ x.val) i = (B *ᵥ x.val) i)
    {i j : ι} (hi : i ∈ D ∪ c '' D) (hj : j ∈ D ∪ c '' D) : A i j = B i j := by
  have h (x : selectedSlots c D) : (A *ᵥ x.val) i = (B *ᵥ x.val) i := by
    rcases hi with hi | ⟨t, ht, rfl⟩
    · exact he x i hi
    · rw [← hA.mulVec x.property.1 t, ← hB.mulVec x.property.1 t, he x t ht]
  have hu (t : ι) (ht : t ∈ D ∪ c '' D) :
      (A *ᵥ orbitInput c t) i = (B *ᵥ orbitInput c t) i :=
    h ⟨_, orbitInput_mem_selectedSlots hc D ht⟩
  rw [← recover_column_on_conjVectors hc A i j, hu j hj,
    hu (c j) ((mem_active_conj_iff hc D j).mpr hj), recover_column_on_conjVectors hc B i j]

theorem selected_matrix_depth_iff (hg : LocalGeometry c d) (D : Set ι) (r : ℕ)
    {A : Matrix ι ι ℂ} (hA : ConjMatrix c A)
    (hs : ∀ i j, A i j ≠ 0 → i ∈ D ∪ c '' D ∧ j ∈ D ∪ c '' D) :
    (∃ B, LocalProgram c d r B ∧
      ∀ x : selectedSlots c D, ∀ i ∈ D, (B *ᵥ x.val) i = (A *ᵥ x.val) i) ↔
    MatrixRadiusLE d r A := by
  constructor
  · rintro ⟨B, hB, he⟩ i j h
    obtain ⟨hi, hj⟩ := hs i j h
    apply hB.radius hg i j
    rwa [selected_matrix_entry_eq hg.involutive D hB.compatible hA he hi hj]
  · exact fun hr => ⟨A, (localProgram_iff hg hA).mpr hr, fun _ _ _ => rfl⟩

theorem slotMapDepthLE_iff (hg : LocalGeometry c d) (D : Set ι) (r : ℕ)
    (F : selectedSlots c D →ₗ[ℝ] selectedSlots c D) :
    SlotMapDepthLE c d r D F ↔ MatrixRadiusLE d r (slotMatrix hg.involutive D F) := by
  simpa only [SlotMapDepthLE, slotMatrix_mulVec] using
    selected_matrix_depth_iff hg D r (slotMatrix_conj hg.involutive D F)
      (slotMatrix_support hg.involutive D F)

/-- Fixed real slots need no propagation. A nonreal slot needs precisely
the distance to its conjugate, also when all slots are requested at once. -/
theorem slotConjugation_iff (hg : LocalGeometry c d) (D : Set ι) (r : ℕ) :
    SlotConjugationDepthLE c d r D ↔ ∀ i ∈ D, d i (c i) ≤ r := by
  classical
  let A : Matrix ι ι ℂ := Matrix.of fun i j =>
    if i ∈ D ∪ c '' D ∧ j = c i then 1 else 0
  have hA : ConjMatrix c A := by
    intro i j
    simp only [A, Matrix.of_apply, mem_active_conj_iff hg.involutive D i, c.injective.eq_iff,
      apply_ite (starRingEnd ℂ), map_zero, map_one]
  have hn (i j : ι) : A i j ≠ 0 ↔ i ∈ D ∪ c '' D ∧ j = c i := by simp [A]
  have hs (i j) (h : A i j ≠ 0) : i ∈ D ∪ c '' D ∧ j ∈ D ∪ c '' D := by
    obtain ⟨hi, rfl⟩ := (hn i j).mp h
    exact ⟨hi, (mem_active_conj_iff hg.involutive D i).mpr hi⟩
  have he (x : selectedSlots c D) (i : ι) (hi : i ∈ D) : (A *ᵥ x.val) i = conj (x.val i) := by
    have hi' : i ∈ D ∪ c '' D := Or.inl hi
    rw [x.property.1 i]
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, hi', true_and, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hh : SlotConjugationDepthLE c d r D ↔ MatrixRadiusLE d r A := by
    rw [← selected_matrix_depth_iff hg D r hA hs]
    unfold SlotConjugationDepthLE
    exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun x =>
      forall_congr' fun i => forall_congr' fun hi => by rw [he x i hi]
  rw [hh]
  constructor
  · exact fun h i hi => h i (c i) ((hn _ _).mpr ⟨Or.inl hi, rfl⟩)
  · intro h i j hij
    obtain ⟨hi, rfl⟩ := (hn i j).mp hij
    rcases hi with hi | ⟨t, ht, rfl⟩
    · exact h i hi
    · rw [hg.invariant]
      exact h t ht

/-- Arbitrary real-linear maps are possible exactly when the completed
selection has diameter at most the allowed depth. -/
theorem allSlotMaps_iff (hg : LocalGeometry c d) (D : Set ι) (r : ℕ) :
    (∀ F : selectedSlots c D →ₗ[ℝ] selectedSlots c D, SlotMapDepthLE c d r D F) ↔
      ∀ i ∈ D ∪ c '' D, ∀ j ∈ D ∪ c '' D, d i j ≤ r := by
  classical
  constructor
  · intro h
    let A : Matrix ι ι ℂ := Matrix.of fun i j =>
      if i ∈ D ∪ c '' D ∧ j ∈ D ∪ c '' D then 1 else 0
    have hA : ConjMatrix c A := by
      intro i j
      simp only [A, Matrix.of_apply, mem_active_conj_iff hg.involutive D,
        apply_ite (starRingEnd ℂ), map_zero, map_one]
    have hs (i j : ι) : A i j ≠ 0 ↔ i ∈ D ∪ c '' D ∧ j ∈ D ∪ c '' D := by
      simp only [A, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    let F : selectedSlots c D →ₗ[ℝ] selectedSlots c D :=
      { toFun := fun x => ⟨A *ᵥ x.val, hA.mulVec x.property.1, fun i hi => by
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, hi, false_and, ↓reduceIte,
            zero_mul, Finset.sum_const_zero]⟩
        map_add' := fun x y => Subtype.ext (Matrix.mulVec_add A x.val y.val)
        map_smul' := fun a x => Subtype.ext (Matrix.mulVec_smul A a x.val) }
    have hr := (selected_matrix_depth_iff hg D r hA (fun i j => (hs i j).mp)).mp (h F)
    exact fun i hi j hj => hr i j ((hs i j).mpr ⟨hi, hj⟩)
  · intro h F
    rw [slotMapDepthLE_iff hg]
    intro i j hij
    obtain ⟨hi, hj⟩ := slotMatrix_support hg.involutive D F i j hij
    exact h i hi j hj

end RSFBase

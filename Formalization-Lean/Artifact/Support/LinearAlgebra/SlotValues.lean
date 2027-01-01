import Artifact.Support.LinearAlgebra.SlotMaps

/-! # Restricting the completed real form to one representative per orbit -/

noncomputable section
namespace RSFBase

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} {c : Equiv.Perm ι}

/-- An input on representatives is arbitrary except that each fixed
coordinate has to be real. -/
def slotValues (c : Equiv.Perm ι) (D : Set ι) : Submodule ℝ (D → ℂ) where
  carrier := {y | ∀ i : D, c i.val = i.val → conj (y i) = y i}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply, map_add, hx i hi, hy i hi]
  smul_mem' := by
    intro r x hx i hi
    rw [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, hx i hi]

/-- Read only the designated representatives. -/
def restrictSlots (c : Equiv.Perm ι) (D : Set ι) :
    selectedSlots c D →ₗ[ℝ] slotValues c D where
  toFun x := ⟨fun i => x.val i.val, fun i hi => (x.property.1 i.val).trans (congrArg x.val hi)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictSlots_injective (c : Equiv.Perm ι) (D : Set ι) :
    Function.Injective (restrictSlots c D) := by
  intro x y he
  have h (i : ι) (hi : i ∈ D) : x.val i = y.val i :=
    congrArg (fun u : slotValues c D => u.val ⟨i, hi⟩) he
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ D ∪ c '' D
  · rcases hi with hi | ⟨j, hj, rfl⟩
    · exact h i hi
    · rw [← x.property.1 j, ← y.property.1 j, h j hj]
  · rw [x.property.2 i hi, y.property.2 i hi]

theorem restrictSlots_surjective (hc : Function.Involutive c) (D : Set ι)
    (hD : ∀ i ∈ D, c i ∈ D → c i = i) : Function.Surjective (restrictSlots c D) := by
  classical
  intro y
  let u (i : ι) : ℂ :=
    if hi : i ∈ D then y.val ⟨i, hi⟩
    else if hj : c i ∈ D then conj (y.val ⟨c i, hj⟩) else 0
  have hu (i : ι) (hi : i ∈ D) : u i = y.val ⟨i, hi⟩ := by simp [u, hi]
  have he (i : ι) (hi : i ∈ D) : conj (u i) = u (c i) := by
    by_cases hj : c i ∈ D
    · rw [hD i hi hj, hu i hi]
      exact y.property ⟨i, hi⟩ (hD i hi hj)
    · rw [hu i hi]
      simp [u, hj, hc i, hi]
  have hzero (i : ι) (hi : i ∉ D ∪ c '' D) : u i = 0 := by
    have h₁ : i ∉ D := fun h => hi (Or.inl h)
    have h₂ : c i ∉ D := fun h => hi (Or.inr ⟨c i, h, hc i⟩)
    simp [u, h₁, h₂]
  have hconj : ConjVector c u := by
    intro i
    by_cases hi : i ∈ D ∪ c '' D
    · rcases hi with hi | ⟨j, hj, rfl⟩
      · exact he i hi
      · rw [← he j hj, starRingEnd_self_apply, hc j]
    · rw [hzero i hi, hzero (c i) (mt (mem_active_conj_iff hc D i).mp hi), map_zero]
  exact ⟨⟨u, hconj, hzero⟩, Subtype.ext (funext fun i => hu i.val i.property)⟩

/-- Restriction and unique completion are inverse real-linear operations. -/
def slotRestrictionEquiv (hc : Function.Involutive c) (D : Set ι)
    (hD : ∀ i ∈ D, c i ∈ D → c i = i) : selectedSlots c D ≃ₗ[ℝ] slotValues c D :=
  LinearEquiv.ofBijective (restrictSlots c D)
    ⟨restrictSlots_injective c D, restrictSlots_surjective hc D hD⟩

/-- The diameter criterion with the map stated directly on the message
space of representative values, including mixed real and complex slots. -/
theorem allSlotValuesMaps_iff [Fintype ι] [DecidableEq ι] {d : ι → ι → ℕ}
    (hg : LocalGeometry c d) (D : Set ι) (hD : ∀ i ∈ D, c i ∈ D → c i = i) (r : ℕ) :
    (∀ G : slotValues c D →ₗ[ℝ] slotValues c D, ∃ A, LocalProgram c d r A ∧
      ∀ x : selectedSlots c D, ∀ i : D, (A *ᵥ x.val) i.val = (G (restrictSlots c D x)).val i) ↔
      ∀ i ∈ D ∪ c '' D, ∀ j ∈ D ∪ c '' D, d i j ≤ r := by
  let e := slotRestrictionEquiv hg.involutive D hD
  rw [← allSlotMaps_iff hg D r]
  constructor
  · intro h F
    let G := e.toLinearMap.comp (F.comp e.symm.toLinearMap)
    obtain ⟨A, hA, he⟩ := h G
    refine ⟨A, hA, fun x i hi => ?_⟩
    have hx : G (restrictSlots c D x) = e (F x) := by
      change e (F (e.symm (e x))) = _
      rw [e.symm_apply_apply]
    exact (he x ⟨i, hi⟩).trans (congrArg (fun u : slotValues c D => u.val ⟨i, hi⟩) hx)
  · intro h G
    let F := e.symm.toLinearMap.comp (G.comp e.toLinearMap)
    obtain ⟨A, hA, he⟩ := h F
    refine ⟨A, hA, fun x i => ?_⟩
    have hx : e (F x) = G (restrictSlots c D x) :=
      e.apply_symm_apply (G (e x))
    exact (he x i.val i.property).trans (congrArg (fun u : slotValues c D => u.val i) hx)

end RSFBase

import Artifact.Support.LinearAlgebra.LocalDepth

/-! # Real-linear maps on selected conjugation orbits -/

noncomputable section
namespace RSFBase

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} {c : Equiv.Perm ι}

/-- Complete selected coordinates by conjugation, requiring real values at
fixed points and vanishing outside the active orbits. -/
def selectedSlots (c : Equiv.Perm ι) (D : Set ι) : Submodule ℝ (ι → ℂ) where
  carrier := {x | ConjVector c x ∧ ∀ i, i ∉ D ∪ c '' D → x i = 0}
  zero_mem' := ⟨fun _ => map_zero _, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    constructor
    · intro i
      rw [Pi.add_apply, Pi.add_apply, map_add, hx, hy]
    · intro i hi
      rw [Pi.add_apply, hx' i hi, hy' i hi, add_zero]
  smul_mem' := by
    rintro r x ⟨hx, hx'⟩
    constructor
    · intro i
      simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, hx i]
    · intro i hi
      rw [Pi.smul_apply, hx' i hi, smul_zero]

theorem mem_active_conj_iff (hc : Function.Involutive c) (D : Set ι) (i : ι) :
    c i ∈ D ∪ c '' D ↔ i ∈ D ∪ c '' D := by
  constructor
  · rintro (h | ⟨j, hj, hji⟩)
    · exact Or.inr ⟨c i, h, hc i⟩
    · exact Or.inl (c.injective hji ▸ hj)
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inr ⟨i, h, rfl⟩
    · exact Or.inl ((hc j).symm ▸ hj)

variable [DecidableEq ι]

/-- Inject one scalar and its conjugate at one orbit. At a fixed point this
gives twice the real part, so that the sum over all labels counts uniformly. -/
def slotOrbit (hc : Function.Involutive c) (D : Set ι) (j : ι) :
    ℂ →ₗ[ℝ] selectedSlots c D := by
  classical
  refine {
    toFun := fun z => ⟨fun i => if j ∈ D ∪ c '' D then
      (if j = i then z else 0) + (if j = c i then conj z else 0) else 0, ?_⟩
    map_add' := ?_
    map_smul' := ?_ }
  · constructor
    · intro i
      by_cases hj : j ∈ D ∪ c '' D
      · simp only [ite_eq_left hj, hc i]
        split_ifs <;> simp [add_comm]
      · simp only [ite_eq_right hj, map_zero]
    · intro i hi
      by_cases hj : j ∈ D ∪ c '' D
      · have hne : j ≠ i := fun e => hi (e ▸ hj)
        have hne' : j ≠ c i := fun e => hi ((mem_active_conj_iff hc D i).mp (e ▸ hj))
        simp [hne, hne']
      · simp [hj]
  · intro z w
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_add, Pi.add_apply, map_add]
    split_ifs <;> ring
  · intro a z
    apply Subtype.ext
    funext i
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    split_ifs <;> ring

theorem slotOrbit_apply (hc : Function.Involutive c) (D : Set ι) {j : ι}
    (hj : j ∈ D ∪ c '' D) (z : ℂ) (i : ι) :
    (slotOrbit hc D j z).val i =
      (if j = i then z else 0) + (if j = c i then conj z else 0) := by
  classical
  simp [slotOrbit, hj]

theorem slotOrbit_inactive (hc : Function.Involutive c) (D : Set ι) {j : ι}
    (hj : j ∉ D ∪ c '' D) (z : ℂ) : slotOrbit hc D j z = 0 := by
  classical
  apply Subtype.ext
  funext i
  simp [slotOrbit, hj]

theorem slotOrbit_conj (hc : Function.Involutive c) (D : Set ι) (j : ι) (z : ℂ) :
    slotOrbit hc D (c j) z = slotOrbit hc D j (conj z) := by
  classical
  by_cases hj : j ∈ D ∪ c '' D
  · apply Subtype.ext
    funext i
    have he : c j = i ↔ j = c i := by rw [← c.injective.eq_iff (a := j) (b := c i), hc i]
    rw [slotOrbit_apply hc D ((mem_active_conj_iff hc D j).mpr hj), slotOrbit_apply hc D hj]
    simp only [he, c.injective.eq_iff, starRingEnd_self_apply, add_comm]
  · rw [slotOrbit_inactive hc D hj,
      slotOrbit_inactive hc D (mt (mem_active_conj_iff hc D j).mp hj)]

variable [Fintype ι]

theorem sum_slotOrbit (hc : Function.Involutive c) (D : Set ι) (x : selectedSlots c D) :
    ∑ j, slotOrbit hc D j (x.val j) = x + x := by
  apply Subtype.ext
  funext i
  have h (j : ι) : (slotOrbit hc D j (x.val j)).val i =
      (if j = i then x.val j else 0) + (if j = c i then conj (x.val j) else 0) := by
    by_cases hj : j ∈ D ∪ c '' D
    · exact slotOrbit_apply hc D hj _ _
    · simp [x.property.2 j hj]
  simp only [Submodule.coe_sum, Finset.sum_apply, h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, x.property.1 (c i), hc i, Submodule.coe_add, Pi.add_apply]

/-- The entry multiplying the complex input coordinate, computed from the
two real directions. This formula also handles fixed coordinates. -/
def slotMatrix (hc : Function.Involutive c) (D : Set ι)
    (F : selectedSlots c D →ₗ[ℝ] selectedSlots c D) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    ((F (slotOrbit hc D j 1)).val i - Complex.I * (F (slotOrbit hc D j Complex.I)).val i) / 2

omit [Fintype ι] in
theorem slotMatrix_conj (hc : Function.Involutive c) (D : Set ι)
    (F : selectedSlots c D →ₗ[ℝ] selectedSlots c D) :
    ConjMatrix c (slotMatrix hc D F) := by
  intro i j
  have h (u : selectedSlots c D) : conj ((F u).val i) = (F u).val (c i) := (F u).property.1 i
  simp only [slotMatrix, Matrix.of_apply, map_div₀, map_sub, map_mul, map_ofNat,
    h, Complex.conj_I, slotOrbit_conj, map_one, map_neg, Submodule.coe_neg, Pi.neg_apply]
  ring

omit [Fintype ι] in
theorem slotMatrix_support (hc : Function.Involutive c) (D : Set ι)
    (F : selectedSlots c D →ₗ[ℝ] selectedSlots c D) (i j : ι)
    (hne : slotMatrix hc D F i j ≠ 0) : i ∈ D ∪ c '' D ∧ j ∈ D ∪ c '' D := by
  constructor
  · by_contra hi
    have h (x : selectedSlots c D) : (F x).val i = 0 := (F x).property.2 i hi
    exact hne (by simp [slotMatrix, h])
  · by_contra hj
    exact hne (by simp [slotMatrix, slotOrbit_inactive hc D hj])

omit [Fintype ι] in
theorem slotMatrix_pair (hc : Function.Involutive c) (D : Set ι)
    (F : selectedSlots c D →ₗ[ℝ] selectedSlots c D) (i j : ι) (z : ℂ) :
    slotMatrix hc D F i j * z + slotMatrix hc D F i (c j) * conj z =
      (F (slotOrbit hc D j z)).val i := by
  have he : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
  have hz : (F (slotOrbit hc D j z)).val i =
      z.re * (F (slotOrbit hc D j 1)).val i +
      z.im * (F (slotOrbit hc D j Complex.I)).val i := by
    conv => lhs; rw [← he]
    simp only [map_add, map_smul]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul]
  rw [hz]
  simp only [slotMatrix, Matrix.of_apply, slotOrbit_conj, map_one, Complex.conj_I, map_neg,
    Submodule.coe_neg, Pi.neg_apply, Complex.re_eq_add_conj, Complex.im_eq_sub_conj]
  rw [div_mul_eq_div_div, Complex.div_I]
  ring

/-- A real-linear map of selected coordinates is the restriction of a
compatible complex matrix supported on the completed selection. -/
theorem slotMatrix_mulVec (hc : Function.Involutive c) (D : Set ι)
    (F : selectedSlots c D →ₗ[ℝ] selectedSlots c D) (x : selectedSlots c D) :
    slotMatrix hc D F *ᵥ x.val = (F x).val := by
  funext i
  let f := fun j => slotMatrix hc D F i j * x.val j
  have h : (∑ j, f j) + (∑ j, f j) = (F x).val i + (F x).val i := by
    calc
      _ = (∑ j, f j) + (∑ j, f (c j)) := by rw [Equiv.sum_comp c f]
      _ = ∑ j, (F (slotOrbit hc D j (x.val j))).val i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f]
        rw [← x.property.1 j, slotMatrix_pair]
      _ = _ := by
        have he := congrArg (fun u => (F u).val i) (sum_slotOrbit hc D x)
        simpa only [map_sum, map_add, Submodule.coe_add, Pi.add_apply, Submodule.coe_sum,
          Finset.sum_apply] using he
  rw [← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

end RSFBase

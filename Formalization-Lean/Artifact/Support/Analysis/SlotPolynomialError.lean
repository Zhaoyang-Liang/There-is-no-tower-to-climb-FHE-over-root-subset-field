import Artifact.Support.LinearAlgebra.SlotMaps
import Artifact.Support.Analysis.ComplexPolynomialError

/-! # Sharp approximation error below the conjugation depth

The scalar circuit model permits arbitrary complex constants, addition and
multiplication without a depth charge. Only moving a value along an edge
increases depth. It contains every coordinate of a local linear program.
-/

noncomputable section
namespace RSFBase

open Matrix Polynomial
open scoped ComplexConjugate

variable {ι : Type*} {c : Equiv.Perm ι} {d : ι → ι → ℕ}

/-- A local polynomial computation at a given output coordinate. -/
inductive LocalPolynomialAt (d : ι → ι → ℕ) : ℕ → ι → ((ι → ℂ) → ℂ) → Prop
  | input (i : ι) : LocalPolynomialAt d 0 i (fun x => x i)
  | const {r i} (a : ℂ) : LocalPolynomialAt d r i (fun _ => a)
  | add {r i f g} (p : LocalPolynomialAt d r i f) (q : LocalPolynomialAt d r i g) :
      LocalPolynomialAt d r i (fun x => f x + g x)
  | mul {r i f g} (p : LocalPolynomialAt d r i f) (q : LocalPolynomialAt d r i g) :
      LocalPolynomialAt d r i (fun x => f x * g x)
  | step {r i j f} (h : d i j ≤ 1) (p : LocalPolynomialAt d r j f) :
      LocalPolynomialAt d (r + 1) i f
  | mono {r s i f} (p : LocalPolynomialAt d r i f) (h : r ≤ s) :
      LocalPolynomialAt d s i f

variable {r : ℕ} {i j : ι}

theorem LocalGeometry.conj_ne_of_depth_lt (hg : LocalGeometry c d) (hr : r < d i (c i)) :
    c i ≠ i := fun e => hr.not_ge (((hg.zero _ _).mpr e.symm).le.trans (Nat.zero_le r))

theorem LocalPolynomialAt.projection (hg : LocalGeometry c d) (h : d i j ≤ r) :
    LocalPolynomialAt d r i (fun x => x j) := by
  induction r generalizing i with
  | zero =>
    have he := (hg.zero i j).mp (Nat.eq_zero_of_le_zero h)
    subst i
    exact .input _
  | succ r ih =>
    by_cases he : d i j = 0
    · exact (ih (i := i) (by omega)).mono (Nat.le_succ r)
    obtain ⟨t, ht, ht'⟩ := hg.step i j (Nat.pos_of_ne_zero he)
    exact .step ht (ih (i := t) (by omega))

theorem LocalPolynomialAt.sum {κ : Type*} (s : Finset κ) (f : κ → (ι → ℂ) → ℂ)
    (h : ∀ j ∈ s, LocalPolynomialAt d r i (f j)) :
    LocalPolynomialAt d r i (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (LocalPolynomialAt.const (d := d) (r := r) (i := i) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h j (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- If the input coordinates within reach are polynomials in one variable,
so is the output, with no condition at all on the other coordinates. -/
theorem LocalPolynomialAt.eval {f : (ι → ℂ) → ℂ} (p : LocalPolynomialAt d r i f)
    (hg : LocalGeometry c d) (x : ℂ → ι → ℂ)
    (hx : ∀ j, d i j ≤ r → ∃ P : ℂ[X], ∀ z, P.eval z = x z j) :
    ∃ P : ℂ[X], ∀ z, P.eval z = f (x z) := by
  induction p with
  | input i => exact hx i ((hg.zero i i).mpr rfl).le
  | const a => exact ⟨C a, fun _ => eval_C⟩
  | add _ _ ih ik =>
    obtain ⟨P, hP⟩ := ih hx
    obtain ⟨Q, hQ⟩ := ik hx
    exact ⟨P + Q, fun z => by rw [eval_add, hP, hQ]⟩
  | mul _ _ ih ik =>
    obtain ⟨P, hP⟩ := ih hx
    obtain ⟨Q, hQ⟩ := ik hx
    exact ⟨P * Q, fun z => by rw [eval_mul, hP, hQ]⟩
  | @step r i j f hij _ ih =>
    exact ih fun t ht => hx t ((hg.triangle i j t).trans
      ((Nat.add_le_add hij ht).trans_eq (Nat.add_comm _ _)))
  | mono _ h ih => exact ih fun t ht => hx t (ht.trans h)

variable [DecidableEq ι]

/-- Vary just the selected pair, keeping every other input fixed. -/
def replaceSlot (hc : Function.Involutive c) {D : Set ι} (x : selectedSlots c D)
    (i : ι) (z : ℂ) : selectedSlots c D :=
  x + slotOrbit hc D i (z - x.val i)

variable {D : Set ι}

theorem replaceSlot_self (hc : Function.Involutive c) (x : selectedSlots c D)
    (hi : i ∈ D) (hne : c i ≠ i) (z : ℂ) : (replaceSlot hc x i z).val i = z := by
  have h : i ∈ D ∪ c '' D := Or.inl hi
  simp only [replaceSlot, Submodule.coe_add, Pi.add_apply, slotOrbit_apply hc D h]
  simp [hne.symm]

theorem replaceSlot_conj (hc : Function.Involutive c) (x : selectedSlots c D)
    (hi : i ∈ D) (hne : c i ≠ i) (z : ℂ) : (replaceSlot hc x i z).val (c i) = conj z := by
  rw [← (replaceSlot hc x i z).property.1 i, replaceSlot_self hc x hi hne]

theorem replaceSlot_other (hc : Function.Involutive c) (x : selectedSlots c D)
    (hi : i ∈ D) (hj : j ≠ i) (hj' : j ≠ c i) (z : ℂ) :
    (replaceSlot hc x i z).val j = x.val j := by
  have h : i ∈ D ∪ c '' D := Or.inl hi
  have he : i ≠ c j := fun e => hj' (by rw [e, hc j])
  simp only [replaceSlot, Submodule.coe_add, Pi.add_apply, slotOrbit_apply hc D h]
  simp [he, hj.symm]

/-- Below the conjugation distance the output is a polynomial in z alone. -/
theorem LocalPolynomialAt.on_slot {f : (ι → ℂ) → ℂ} (p : LocalPolynomialAt d r i f)
    (hg : LocalGeometry c d) (x : selectedSlots c D) (hi : i ∈ D) (hr : r < d i (c i)) :
    ∃ P : ℂ[X], ∀ z, P.eval z = f (replaceSlot hg.involutive x i z).val := by
  have hne : c i ≠ i := hg.conj_ne_of_depth_lt hr
  refine p.eval hg (fun z => (replaceSlot hg.involutive x i z).val) fun j hj => ?_
  by_cases he : j = i
  · subst j
    exact ⟨X, fun z => by rw [eval_X, replaceSlot_self hg.involutive x hi hne]⟩
  · have he' : j ≠ c i := fun e => hr.not_ge (e ▸ hj)
    exact ⟨C (x.val j), fun z => by rw [eval_C, replaceSlot_other hg.involutive x hi he he']⟩

/-- Even with arbitrary local complex polynomial operations the best
uniform error on the disk is R times the magnitude of the conjugate term.
The witness uses just one local multiplication by a constant. -/
theorem slotPolynomial_error_isLeast (hg : LocalGeometry c d) (x : selectedSlots c D)
    (hi : i ∈ D) (hr : r < d i (c i)) (a b : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsLeast {ε : ℝ | ∃ f, LocalPolynomialAt d r i f ∧ ∀ z : ℂ, ‖z‖ ≤ R →
      ‖f (replaceSlot hg.involutive x i z).val - (a * z + b * conj z)‖ ≤ ε} (R * ‖b‖) := by
  have hne : c i ≠ i := hg.conj_ne_of_depth_lt hr
  constructor
  · refine ⟨fun y => a * y i, .mul (.const a) ((LocalPolynomialAt.input i).mono (Nat.zero_le _)),
      fun z hz => ?_⟩
    dsimp only
    rw [replaceSlot_self hg.involutive x hi hne]
    simpa only [eval_mul, eval_C, eval_X] using complexPolynomial_error_upper a b z hz
  · rintro ε ⟨f, p, h⟩
    obtain ⟨P, hP⟩ := p.on_slot hg x hi hr
    obtain ⟨z, hz, he⟩ := complexPolynomial_error_lower a b hR P
    rw [hP] at he
    exact he.trans (h z hz)

variable [Fintype ι]

/-- The more permissive scalar circuit model contains every output of
each matrix program, even if its weights do not respect conjugation. -/
theorem MatrixProgram.localPolynomialAt {W : (ι → ℂ) → Prop} {L : Matrix ι ι ℂ → Prop}
    {A : Matrix ι ι ℂ} (p : MatrixProgram W L d r A) (hg : LocalGeometry c d) (i : ι) :
    LocalPolynomialAt d r i (fun x => (A *ᵥ x) i) := by
  refine LocalPolynomialAt.sum Finset.univ (fun j x => A i j * x j) fun j _ => ?_
  by_cases h : A i j = 0
  · simp only [h, zero_mul]
    exact .const 0
  exact .mul (.const _) (LocalPolynomialAt.projection hg (p.radius hg i j h))

/-- The same bound is attained in the original model by the compatible
diagonal with weights a and its conjugate on the selected pair. -/
theorem slotLinear_error_isLeast (hg : LocalGeometry c d) (x : selectedSlots c D)
    (hi : i ∈ D) (hr : r < d i (c i)) (a b : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsLeast {ε : ℝ | ∃ A, LocalProgram c d r A ∧ ∀ z : ℂ, ‖z‖ ≤ R →
      ‖(A *ᵥ (replaceSlot hg.involutive x i z).val) i - (a * z + b * conj z)‖ ≤ ε}
      (R * ‖b‖) := by
  have hne : c i ≠ i := hg.conj_ne_of_depth_lt hr
  let w := slotOrbit hg.involutive D i a
  have hw : w.val i = a := by
    unfold w
    rw [slotOrbit_apply hg.involutive D (Or.inl hi : i ∈ D ∪ c '' D)]
    simp [hne.symm]
  constructor
  · have p : LocalProgram c d 0 (diagonal w.val) := by
      simpa only [mul_one] using MatrixProgram.diag w.val w.property.1
        (MatrixProgram.input (L := ConjMatrix c) (d := d))
    refine ⟨_, p.mono (Nat.zero_le r), fun z hz => ?_⟩
    rw [Matrix.mulVec_diagonal, hw, replaceSlot_self hg.involutive x hi hne]
    simpa only [eval_mul, eval_C, eval_X] using complexPolynomial_error_upper a b z hz
  · rintro ε ⟨A, p, he⟩
    exact (slotPolynomial_error_isLeast hg x hi hr a b hR).2
      ⟨_, p.localPolynomialAt hg i, he⟩

/-- Local polynomial operations cannot reduce the depth of exact
conjugation, even when every output has its own unrestricted circuit. -/
theorem slotConjugation_poly_iff (hg : LocalGeometry c d) (D : Set ι) (r : ℕ) :
    (∀ i ∈ D, ∃ f, LocalPolynomialAt d r i f ∧
      ∀ x : selectedSlots c D, f x.val = conj (x.val i)) ↔
    ∀ i ∈ D, d i (c i) ≤ r := by
  constructor
  · intro h i hi
    obtain ⟨f, p, he⟩ := h i hi
    by_contra! hr
    let x : selectedSlots c D := 0
    have hne : c i ≠ i := hg.conj_ne_of_depth_lt hr
    have hbad : (1 : ℝ) * ‖(1 : ℂ)‖ ≤ 0 := by
      apply (slotPolynomial_error_isLeast hg x hi hr 0 1 zero_le_one).2
      refine ⟨f, p, fun z _ => ?_⟩
      rw [he, replaceSlot_self hg.involutive x hi hne]
      simp
    norm_num at hbad
  · intro h i hi
    obtain ⟨A, p, he⟩ := (slotConjugation_iff hg D r).mpr h
    exact ⟨_, p.localPolynomialAt hg i, fun x => he x i hi⟩

end RSFBase

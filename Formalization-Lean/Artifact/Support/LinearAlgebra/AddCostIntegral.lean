import Artifact.Support.LinearAlgebra.AddCost
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic

/-! # Scalar changes for programs of additions and subtractions

A program on embedded inputs stays inside the additive image at each step.
Conversely, a program for an integer matrix acts on any additive commutative
group by transporting its columns on the integer standard basis.
-/

namespace RSFBase.AddCost

open Matrix

variable {V W X Y R S I J : Type*} {n : ℕ}

/-- Programs on the image of an additive map lift step by step, including
the intermediate values. Only identifying the outputs needs injectivity. -/
theorem Program.of_map [AddCommGroup V] [AddCommGroup W] (f : V →+ W)
    {A : Set V} {B : Set W} (h : Program (f '' A) n B) :
    ∃ T, Program A n T ∧ f '' T = B := by
  induction h with
  | start => exact ⟨A, Program.start, rfl⟩
  | @step l D a b c _ ha hb hc ih =>
    obtain ⟨T, hp, rfl⟩ := ih
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    rcases hc with rfl | rfl
    · exact ⟨insert (x + y) T, hp.step hx hy (Or.inl rfl), by rw [Set.image_insert_eq, map_add]⟩
    · exact ⟨insert (x - y) T, hp.step hx hy (Or.inr rfl), by rw [Set.image_insert_eq, map_sub]⟩

section Additive
variable [AddCommGroup R] [AddCommGroup S] {u : I → X → R} {v : J → X → R}

private theorem image_input (f : (X → R) →+ (Y → S)) (u : I → X → R) :
    f '' {a | Input u a} = {a | Input (fun i => f (u i)) a} := by
  ext a
  constructor
  · rintro ⟨b, (rfl | ⟨i, rfl⟩), rfl⟩
    · exact Or.inl (map_zero f)
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, Or.inl rfl, map_zero f⟩
    · exact ⟨u i, Or.inr ⟨i, rfl⟩, rfl⟩

/-- Applying the same additive transformation to every available quantity
preserves the number of operations. -/
theorem map_quantities (f : (X → R) →+ (Y → S)) (h : AddCost n u v) :
    AddCost n (fun i => f (u i)) (fun j => f (v j)) := by
  obtain ⟨l, T, hl, hp, hv⟩ := h
  have hp' := hp.map f
  rw [image_input] at hp'
  exact ⟨l, _, hl, hp', fun j => Set.mem_image_of_mem f (hv j)⟩

/-- Reflect a uniform program through an injective additive homomorphism. -/
theorem of_map_injective (f : R →+ S) (hf : Function.Injective f)
    (h : AddCost n (fun i x => f (u i x)) (fun j x => f (v j x))) :
    AddCost n u v := by
  obtain ⟨l, T, hl, hp, hv⟩ := h
  change Program {a | Input (fun i => f.compLeft X (u i)) a} l T at hp
  rw [← image_input] at hp
  obtain ⟨U, hU, rfl⟩ := hp.of_map (f.compLeft X)
  refine ⟨l, U, hl, hU, ?_⟩
  intro j
  obtain ⟨b, hb, he⟩ := hv j
  have he' : b = v j := funext fun x => hf (congrFun he x)
  exact he' ▸ hb

end Additive

section Matrices
variable [Fintype I]

/-- Restrict the input vectors to the embedded subring, then lift all
intermediate computations back through the embedding. -/
theorem of_map_mulVec [Ring R] [Ring S] (f : R →+* S) (hf : Function.Injective f)
    (M : Matrix J I R)
    (h : AddCost n (fun i x => x i) (fun j x => (M.map f *ᵥ x) j)) :
    AddCost n (fun i x => x i) (fun j x => (M *ᵥ x) j) := by
  apply of_map_injective f.toAddMonoidHom hf
  have h' := h.precomp (fun x : I → R => f ∘ x)
  change AddCost n (fun i x => f (x i)) (fun j x => f ((M *ᵥ x) j))
  simp_rw [RingHom.map_mulVec]
  exact h'

/-- An integer matrix with a complex addition program has an integer one
with the same cost bound. -/
theorem of_complex_mulVec (M : Matrix J I ℤ)
    (h : AddCost n (fun i x => x i) (fun j x => (M.map (algebraMap ℤ ℂ) *ᵥ x) j)) :
    AddCost n (fun i x => x i) (fun j x => (M *ᵥ x) j) :=
  of_map_mulVec (algebraMap ℤ ℂ) (FaithfulSMul.algebraMap_injective ℤ ℂ) M h

/-- Taking the nonsingular inverse of a unimodular matrix commutes with
arbitrary changes of the commutative coefficient ring. -/
theorem map_nonsing_inv [DecidableEq I] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix I I R) (hM : IsUnit M.det) :
    (M⁻¹).map f = (M.map f)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M hM, Matrix.map_one _ (map_zero f) (map_one f)]

theorem of_complex_inv_mulVec [DecidableEq I] (M : Matrix I I ℤ) (hM : IsUnit M.det)
    (h : AddCost n (fun i x => x i) (fun j x => ((M.map (algebraMap ℤ ℂ))⁻¹ *ᵥ x) j)) :
    AddCost n (fun i x => x i) (fun j x => (M⁻¹ *ᵥ x) j) := by
  apply of_complex_mulVec
  rw [map_nonsing_inv _ _ hM]
  exact h


/-- An integer addition program applies over every additive commutative
group. Evaluate its quantities on the standard basis, then use those
integer coefficients to act on the new inputs by repeated addition. -/
theorem zsmul_of_int_mulVec (G : Type*) [AddCommGroup G] (M : Matrix J I ℤ)
    (h : AddCost n (fun i x => x i) (fun j x => (M *ᵥ x) j)) :
    AddCost n (fun i x => x i) (fun j (x : I → G) => ∑ i, M j i • x i) := by
  classical
  let f : ((I → ℤ) → ℤ) →+ ((I → G) → G) :=
    { toFun := fun a x => ∑ i, a (Pi.single i 1) • x i
      map_zero' := by
        funext x
        simp
      map_add' := by
        intro a b
        funext x
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  have hin : (fun i => f (fun x => x i)) = (fun i (x : I → G) => x i) := by
    funext i x
    change (∑ j, (Pi.single j 1 : I → ℤ) i • x j) = x i
    simp [Pi.single_apply, ite_smul]
  have hout : (fun j => f (fun x => (M *ᵥ x) j)) =
      (fun j (x : I → G) => ∑ i, M j i • x i) := by
    funext j x
    change (∑ i, (M *ᵥ Pi.single i 1) j • x i) = _
    simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← hin, ← hout]
  exact map_quantities f h

end Matrices

end RSFBase.AddCost

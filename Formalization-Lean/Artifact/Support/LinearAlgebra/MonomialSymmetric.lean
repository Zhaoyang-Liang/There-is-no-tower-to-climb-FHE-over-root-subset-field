import Artifact.Support.Combinatorics.Rearrangement
import Artifact.Support.LinearAlgebra.Alternant

/-! # Integer spans of monomial symmetric functions and Schur values -/

noncomputable section
namespace RSFBase

open Matrix

variable {k : ℕ}

/-- Distinct rearrangements of a tuple. Equal exponent entries do not introduce multiplicities. -/
def exponentOrbit (a : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin k) => a ∘ σ

theorem mem_exponentOrbit {a b : Fin k → ℕ} :
    b ∈ exponentOrbit a ↔ ∃ σ : Equiv.Perm (Fin k), b = a ∘ σ := by
  simp [exponentOrbit, eq_comm]

theorem self_mem_exponentOrbit (a : Fin k → ℕ) : a ∈ exponentOrbit a :=
  mem_exponentOrbit.mpr ⟨1, rfl⟩

theorem comp_mem_exponentOrbit {a b : Fin k → ℕ} (hb : b ∈ exponentOrbit a)
    (σ : Equiv.Perm (Fin k)) : b ∘ σ ∈ exponentOrbit a := by
  obtain ⟨τ, rfl⟩ := mem_exponentOrbit.mp hb
  exact mem_exponentOrbit.mpr ⟨τ * σ, rfl⟩

/-- Sum of the distinct monomials in the permutation orbit of a given tuple. -/
def monomialSymmValue {E : Type*} [CommRing E] (a : Fin k → ℕ) (x : Fin k → E) : E :=
  ∑ b ∈ exponentOrbit a, ∏ i, x i ^ b i

/-- The orbit sum is invariant under a permutation of the inputs. -/
theorem monomialSymmValue_comp {E : Type*} [CommRing E] (a : Fin k → ℕ)
    (x : Fin k → E) (σ : Equiv.Perm (Fin k)) :
    monomialSymmValue a (x ∘ σ) = monomialSymmValue a x := by
  refine Finset.sum_bij' (fun b _ => b ∘ σ.symm) (fun b _ => b ∘ σ)
    (fun _ hb => comp_mem_exponentOrbit hb σ.symm)
    (fun _ hb => comp_mem_exponentOrbit hb σ) ?_ ?_ ?_
  · intro b _
    ext i
    simp
  · intro b _
    ext i
    simp
  · intro b _
    simpa using Equiv.prod_comp σ (fun i => x i ^ (b ∘ σ.symm) i)

/-- Each distinct exponent tuple shifts one set of columns in the alternant.
No division or hypothesis on the inputs is needed for this identity. -/
theorem monomialSymmValue_mul_alternant {E : Type*} [CommRing E]
    (a d : Fin k → ℕ) (x : Fin k → E) :
    monomialSymmValue a x * alternant d x =
      ∑ b ∈ exponentOrbit a, alternant (fun i => b i + d i) x := by
  simp only [alternant, det_apply', Matrix.of_apply, pow_add, Finset.prod_mul_distrib]
  rw [Finset.mul_sum, Finset.sum_comm (s := exponentOrbit a)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← monomialSymmValue_comp a x σ, monomialSymmValue, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact mul_left_comm _ _ _

/-- When the inputs are distinct, divide by the Vandermonde determinant. -/
theorem monomialSymmValue_eq_sum {E : Type*} [Field E] {x : Fin k → E}
    (hx : Function.Injective x) (a : Fin k → ℕ) :
    monomialSymmValue a x = ∑ b ∈ exponentOrbit a, alternantRatio (fun i => b i + i.val) x := by
  have h := det_vandermonde_ne_zero_iff.mpr hx
  apply mul_right_cancel₀ h
  rw [Finset.sum_mul]
  simp only [alternantRatio, div_mul_cancel₀ _ h]
  exact monomialSymmValue_mul_alternant a Fin.val x

variable {E L : Type*} {m : ℕ}

theorem map_monomialSymmValue [CommRing E] [CommRing L] (f : E →+* L)
    (a : Fin k → ℕ) (x : Fin k → E) :
    f (monomialSymmValue a x) = monomialSymmValue a (f ∘ x) := by
  simp only [monomialSymmValue, map_sum, map_prod, map_pow, Function.comp_apply]

theorem map_schurValue [Field E] [Field L] (f : E →+* L)
    (a : RectTuple k m) (x : Fin k → E) :
    f (schurValue a x) = schurValue a (f ∘ x) := by
  simp only [schurValue, map_div₀, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 2 <;> ext i j <;>
    simp only [Matrix.map_apply, Matrix.of_apply, vandermonde_apply, map_pow, Function.comp_apply]

variable {m : ℕ} {E : Type*} [Field E] {x : Fin k → E}

/-- Weight used to induct over the rectangular tuples. -/
def shiftedSquareWeight (a : RectTuple k m) : ℕ := ∑ i, ((a i).val + i.val) ^ 2

/-- Off-diagonal alternants either vanish or give a signed Schur value of
strictly lower weight. The strict decrease holds even with repeated exponents. -/
theorem shifted_alternant_lower (h : k ≤ m) (a : RectTuple k m) (x : Fin k → E)
    {b : Fin k → ℕ} (hb : b ∈ exponentOrbit (fun i => (a i).val))
    (hne : b ≠ fun i => (a i).val) :
    alternantRatio (fun i => b i + i.val) x = 0 ∨
      ∃ (c : RectTuple k m) (s : ℤˣ), shiftedSquareWeight c < shiftedSquareWeight a ∧
        alternantRatio (fun i => b i + i.val) x = (s : ℤ) • schurValue c x := by
  have hp := mem_exponentOrbit.mp hb
  have hd (i : Fin k) : b i + i.val < m := by
    obtain ⟨τ, rfl⟩ := hp
    change (a (τ i)).val + i.val < m
    have := (a (τ i)).isLt
    omega
  rcases alternantRatio_sort h (fun i => b i + i.val) hd x with hz | ⟨c, σ, he, hs⟩
  · exact Or.inl hz
  refine Or.inr ⟨c, Equiv.Perm.sign σ, ?_, hs⟩
  have ha : Monotone fun i => (a i).val := fun _ _ hij => a.monotone hij
  have hw := sum_sq_shift_lt_of_permutation ha hp hne
  have hc : shiftedSquareWeight c = ∑ i, (b i + i.val) ^ 2 := by
    unfold shiftedSquareWeight
    simpa only [he] using Equiv.sum_comp σ (fun i => (b i + i.val) ^ 2)
  rw [hc]
  exact hw

/-- The diagonal Schur term occurs once. All remaining terms belong to any
integer submodule already containing the lower-weight Schur values. -/
theorem monomialSymmValue_mem_iff (h : k ≤ m) (hx : Function.Injective x)
    (p : Submodule ℤ E) (a : RectTuple k m)
    (hprev : ∀ c : RectTuple k m, shiftedSquareWeight c < shiftedSquareWeight a →
      schurValue c x ∈ p) :
    monomialSymmValue (fun i => (a i).val) x ∈ p ↔ schurValue a x ∈ p := by
  rw [monomialSymmValue_eq_sum hx, ← Finset.add_sum_erase _ _ (self_mem_exponentOrbit _)]
  apply p.add_mem_iff_left
  refine p.sum_mem fun b hb => ?_
  obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
  rcases shifted_alternant_lower h a x hb hne with hz | ⟨c, s, hc, he⟩
  · rw [hz]
    exact p.zero_mem
  · rw [he]
    exact p.smul_mem _ (hprev c hc)

/-- Monomial symmetric functions and Schur values span the same integer
submodule for every rectangular set of exponents and pairwise distinct inputs. -/
theorem span_monomialSymmValue_eq_span_schurValue (h : k ≤ m) (hx : Function.Injective x) :
    Submodule.span ℤ (Set.range (fun a : RectTuple k m =>
      monomialSymmValue (fun i => (a i).val) x)) =
      Submodule.span ℤ (Set.range (fun a : RectTuple k m => schurValue a x)) := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro a
    exact (monomialSymmValue_mem_iff h hx _ a
      (fun c _ => Submodule.subset_span (Set.mem_range_self c))).mpr
        (Submodule.subset_span (Set.mem_range_self a))
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro a
    induction a using (measure (@shiftedSquareWeight k m)).wf.induction with
    | h a ih =>
      exact (monomialSymmValue_mem_iff h hx _ a ih).mp
        (Submodule.subset_span (Set.mem_range_self a))

end RSFBase

import Artifact.Support.LinearAlgebra.AddCost
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # One pass of coefficient differencing and its inverse -/

noncomputable section
namespace RSFBase
open MvPolynomial

variable {T R : Type*} [CommRing R] {k : ℕ}

/-- The coefficient array on the box of exponents strictly below m. Each
coordinate is a function of the common input, so the order of operations
is uniform in that input. -/
def coeffArray (m : ℕ) (P : T → MvPolynomial (Fin k) R) :
    (Fin k → Fin m) → T → R :=
  fun d x => coeff (Finsupp.equivFunOnFinite.symm (fun i => (d i).val)) (P x)

/-- A coefficient outside the box is zero whenever every nonzero entry
is known to have exponents bounded by m. -/
private theorem read_coeffArray (m : ℕ) (P : T → MvPolynomial (Fin k) R) (d : Fin k →₀ ℕ)
    (hb : ∀ x, coeff d (P x) ≠ 0 → ∀ i, d i < m) :
    (fun x => coeff d (P x)) = 0 ∨
      ∃ t : Fin k → Fin m, (∀ i, (t i).val = d i) ∧
        (fun x => coeff d (P x)) = coeffArray m P t := by
  by_cases h : ∀ i, d i < m
  · let t : Fin k → Fin m := fun i => ⟨d i, h i⟩
    refine Or.inr ⟨t, fun _ => rfl, ?_⟩
    have he : Finsupp.equivFunOnFinite.symm (fun i => (t i).val) = d :=
      Finsupp.ext fun _ => rfl
    unfold coeffArray
    rw [he]
  · exact Or.inl (funext fun x => by_contra fun h' => h (hb x h'))

/-- The coefficient after multiplying by Xᵢ reads a shifted input, or zero
if there is no predecessor. -/
private theorem read_coeffArray_X (m : ℕ) (P : T → MvPolynomial (Fin k) R)
    (d : Fin k →₀ ℕ) (i : Fin k)
    (hb : ∀ x, coeff (d - Finsupp.single i 1) (P x) ≠ 0 →
      ∀ a, (d - Finsupp.single i 1 : Fin k →₀ ℕ) a < m) :
    (fun x => coeff d (X i * P x)) = 0 ∨
      ∃ t : Fin k → Fin m, (∀ a, (t a).val = (d - Finsupp.single i 1 : Fin k →₀ ℕ) a) ∧
        (fun x => coeff d (X i * P x)) = coeffArray m P t := by
  by_cases hi : i ∈ d.support
  · simp only [coeff_X_mul', ite_eq_left hi]
    exact read_coeffArray m P _ hb
  · exact Or.inl (funext fun x => by simp [coeff_X_mul', hi])

private theorem card_coeffArray (k m : ℕ) : Nat.card (Fin k → Fin m) = m ^ k := by
  simp

/-- Multiplication by a single difference uses at most one subtraction
per entry of the box. This forward computation never needs larger exponents. -/
theorem coeffArray_difference_cost (m : ℕ) (P : T → MvPolynomial (Fin k) R) (i j : Fin k) :
    AddCost (m ^ k) (coeffArray m P)
      (coeffArray m (fun x => (X i - X j) * P x)) := by
  rw [← card_coeffArray k m]
  apply AddCost.one_per_output
  intro d
  let D := Finsupp.equivFunOnFinite.symm (fun a => (d a).val)
  have h (s : Fin k) : AddCost.Input (coeffArray m P) (fun x => coeff D (X s * P x)) := by
    have hb (x : T) (_ : coeff (D - Finsupp.single s 1) (P x) ≠ 0) (a : Fin k) :
        (D - Finsupp.single s 1 : Fin k →₀ ℕ) a < m := by
      rw [Finsupp.tsub_apply]
      exact (Nat.sub_le _ _).trans_lt (d a).isLt
    rcases read_coeffArray_X m P D s hb with hz | ⟨t, _, ht⟩
    · exact Or.inl hz
    · exact Or.inr ⟨t, ht⟩
  refine ⟨_, _, h i, h j, Or.inr ?_⟩
  funext x
  change coeff D ((X i - X j) * P x) = coeff D (X i * P x) - coeff D (X j * P x)
  rw [sub_mul, coeff_sub]

/-- Division by a single difference is a partial sum along each diagonal.
For d the two operands are Q[d+eᵢ] and P[d+eᵢ-eⱼ], where Q=(Xᵢ-Xⱼ)P.
If a required exponent lies outside the box its coefficient vanishes. -/
theorem coeffArray_difference_inverse_cost (m : ℕ) (P : T → MvPolynomial (Fin k) R)
    {i j : Fin k} (hij : i ≠ j)
    (hP : ∀ x a, degreeOf a (P x) < m)
    (hQ : ∀ x a, degreeOf a ((X i - X j) * P x) < m) :
    AddCost (m ^ k) (coeffArray m (fun x => (X i - X j) * P x))
      (coeffArray m P) := by
  let Q := fun x => (X i - X j) * P x
  let rank := fun t : Fin k → Fin m => m - (t i).val
  rw [← card_coeffArray k m]
  apply AddCost.recurrence rank
  intro d
  let D := Finsupp.equivFunOnFinite.symm (fun a => (d a).val)
  let E := Finsupp.single i 1 + D
  refine ⟨fun x => coeff E (Q x), fun x => coeff E (X j * P x), ?_, ?_, Or.inl ?_⟩
  · apply Or.inl
    rcases read_coeffArray m Q E (fun x hx a =>
      (monomial_le_degreeOf a (mem_support_iff.mpr hx)).trans_lt (hQ x a)) with hz | ⟨t, _, ht⟩
    · exact Or.inl hz
    · exact Or.inr ⟨t, ht⟩
  · rcases read_coeffArray_X m P E j (fun x hx a =>
      (monomial_le_degreeOf a (mem_support_iff.mpr hx)).trans_lt (hP x a)) with hz | ⟨t, hte, ht⟩
    · exact Or.inl (Or.inl hz)
    · refine Or.inr ⟨t, ?_, ht⟩
      have hi : (t i).val = 1 + (d i).val := by
        rw [hte, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, Nat.sub_zero]
        simp only [E, Finsupp.add_apply, Finsupp.single_eq_same]
        rfl
      dsimp only [rank]
      omega
  · funext x
    change coeff D (P x) = coeff E ((X i - X j) * P x) + coeff E (X j * P x)
    rw [sub_mul, coeff_sub, sub_add_cancel]
    exact (coeff_X_mul D i (P x)).symm

end RSFBase

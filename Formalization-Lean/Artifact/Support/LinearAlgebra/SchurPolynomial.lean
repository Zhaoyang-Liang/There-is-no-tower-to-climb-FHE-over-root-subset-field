import Artifact.Support.LinearAlgebra.Alternant
import Artifact.Support.LinearAlgebra.SchurIntegral
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # The Schur polynomial over ℤ from its alternant

The determinant identity holds in the polynomial ring, so the polynomial
can also be evaluated where the Vandermonde determinant vanishes.
-/

namespace RSFBase
open Matrix MvPolynomial
variable {k : ℕ}

local notation "P" => MvPolynomial (Fin k) ℤ

/-- Each term of the determinant uses exactly one power of each variable. -/
theorem degreeOf_alternant_le (i : Fin k) (d : Fin k → ℕ) {D : ℕ}
    (hd : ∀ j, d j ≤ D) :
    degreeOf i (Matrix.of fun r j : Fin k => (X r : P) ^ d j).det ≤ D := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply (degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun σ _ => ?_
  have h : degreeOf i (∏ j : Fin k, (X j : P) ^ d (σ j)) ≤ D := by
    apply (degreeOf_prod_le _ _ _).trans
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [degreeOf_X_self_pow]
      exact hd _
    · exact fun j _ hji => degreeOf_X_pow_of_ne _ hji.symm
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using h
  · simpa [hs, Units.smul_def, degreeOf_neg] using h

private theorem one_le_degreeOf_diff (i j : Fin k) (hne : i ≠ j) :
    1 ≤ degreeOf i ((X i : P) - X j) := by
  have h := degreeOf_add_le i ((X i : P) - X j) (X j)
  rw [sub_add_cancel, degreeOf_X_self, degreeOf_X_of_ne hne, max_eq_left (Nat.zero_le _)] at h
  exact h

/-- The Vandermonde determinant has degree exactly k-1 in each variable. -/
theorem degreeOf_det_vandermonde_X (i : Fin k) :
    degreeOf i (vandermonde (X : Fin k → P)).det = k - 1 := by
  apply le_antisymm
  · exact degreeOf_alternant_le i Fin.val (fun j => by omega)
  have hn (r : Fin k) (j : Fin k) (hj : j ∈ Finset.Ioi r) : (X j : P) - X r ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (Finset.mem_Ioi.mp hj).ne')
  rw [Matrix.det_vandermonde, degreeOf_prod_eq _ _ (fun r _ => Finset.prod_ne_zero_iff.mpr (hn r))]
  let b (r : Fin k) := (if r = i then (Finset.Ioi i).card else 0) + (if r < i then 1 else 0)
  have hb : ∑ r : Fin k, b r = k - 1 := by
    have he : (Finset.univ.filter (fun j => j < i)) = Finset.Iio i := by ext; simp
    simp only [b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.card_filter, he, Fin.card_Ioi, Fin.card_Iio]
    omega
  rw [← hb]
  apply Finset.sum_le_sum
  intro r _
  rw [degreeOf_prod_eq _ _ (hn r)]
  by_cases he : r = i
  · subst r
    simp only [b, ↓reduceIte, lt_self_iff_false, add_zero]
    rw [show (Finset.Ioi i).card = ∑ _ ∈ Finset.Ioi i, (1 : ℕ) by simp]
    apply Finset.sum_le_sum
    intro j hj
    rw [← degreeOf_neg, neg_sub]
    exact one_le_degreeOf_diff _ _ (Finset.mem_Ioi.mp hj).ne
  by_cases h : r < i
  · simp only [b, he, h, ↓reduceIte, zero_add]
    exact (one_le_degreeOf_diff i r h.ne').trans
      (Finset.single_le_sum (f := fun j => degreeOf i ((X j : P) - X r)) (fun _ _ => Nat.zero_le _) (Finset.mem_Ioi.mpr h))
  · simp [b, he, h]

variable {m : ℕ}

private theorem exists_schurPolynomial (a : RectTuple k m) :
    ∃ p : P, p.IsSymmetric ∧
      alternant (fun j => (a j).val + j.val) (X : Fin k → P) =
        (vandermonde (X : Fin k → P)).det * p := by
  let S := symmetricSubalgebra (Fin k) ℤ
  have h (j : ℕ) : (Finset.univ.val.map (X : Fin k → P)).esymm j ∈
      Set.range (algebraMap S P) := by
    rw [← esymm_eq_multiset_esymm]
    exact ⟨⟨_, esymm_isSymmetric (Fin k) ℤ j⟩, rfl⟩
  obtain ⟨p, hp⟩ := det_power_eq_det_vandermonde_mul _ h (fun j => (a j).val + j.val)
  exact ⟨p.val, p.property, hp⟩

/-- The symmetric integer polynomial characterized by the alternant identity. -/
noncomputable def schurPolynomial (a : RectTuple k m) : P :=
  (exists_schurPolynomial a).choose

theorem schurPolynomial_isSymmetric (a : RectTuple k m) :
    (schurPolynomial a).IsSymmetric :=
  (exists_schurPolynomial a).choose_spec.1

theorem alternant_eq_det_mul_schurPolynomial (a : RectTuple k m) :
    alternant (fun j => (a j).val + j.val) (X : Fin k → P) =
      (vandermonde (X : Fin k → P)).det * schurPolynomial a :=
  (exists_schurPolynomial a).choose_spec.2

/-- The rectangular bound applies separately to every variable. -/
theorem degreeOf_schurPolynomial_le (a : RectTuple k m) (i : Fin k) :
    degreeOf i (schurPolynomial a) ≤ m - k := by
  by_cases hp : schurPolynomial a = 0
  · simp [hp]
  have hv : (vandermonde (X : Fin k → P)).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr X_injective
  have hd : degreeOf i (alternant (fun j => (a j).val + j.val) (X : Fin k → P)) ≤
      m - k + (k - 1) := by
    apply degreeOf_alternant_le
    intro j
    have := (a j).isLt
    omega
  rw [alternant_eq_det_mul_schurPolynomial, degreeOf_mul_eq hv hp,
    degreeOf_det_vandermonde_X] at hd
  omega

/-- At pairwise distinct points this polynomial evaluates to the determinant quotient. -/
theorem aeval_schurPolynomial {E : Type*} [Field E] {x : Fin k → E}
    (hx : Function.Injective x) (a : RectTuple k m) :
    MvPolynomial.aeval x (schurPolynomial a) = schurValue a x := by
  let ev := (MvPolynomial.aeval x : P →ₐ[ℤ] E)
  have h := congrArg ev (alternant_eq_det_mul_schurPolynomial a)
  rw [alternant, map_mul, AlgHom.map_det, AlgHom.mapMatrix_apply,
    AlgHom.map_det, AlgHom.mapMatrix_apply] at h
  have hd : (vandermonde (X : Fin k → P)).map ev = vandermonde x := by
    ext i j
    simp [Matrix.map_apply, vandermonde_apply, ev]
  have hn : (Matrix.of fun i j => (X i : P) ^ ((a j).val + j.val)).map ev =
      Matrix.of (fun i j => x i ^ ((a j).val + j.val)) := by
    ext i j
    simp [Matrix.map_apply, ev]
  rw [hd, hn] at h
  rw [schurValue, h, mul_div_cancel_left₀ _ (det_vandermonde_ne_zero_iff.mpr hx)]

end RSFBase

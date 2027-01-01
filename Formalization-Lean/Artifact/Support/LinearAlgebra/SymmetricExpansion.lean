import Artifact.Support.LinearAlgebra.MonomialSymmetric
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Expansion of bounded symmetric polynomials by permutation orbits -/

namespace RSFBase

open MvPolynomial

variable {k m : ℕ} {R : Type*} [CommRing R]

/-- The sorted exponent tuple is the unique representative of its orbit. -/
theorem rectTuple_eq_of_mem_exponentOrbit {a b : RectTuple k m} {d : Fin k → ℕ}
    (ha : d ∈ exponentOrbit (fun i => (a i).val))
    (hb : d ∈ exponentOrbit (fun i => (b i).val)) : a = b := by
  obtain ⟨σ, hσ⟩ := mem_exponentOrbit.mp ha
  obtain ⟨τ, hτ⟩ := mem_exponentOrbit.mp hb
  have h1 : d ∘ σ.symm = fun i => (a i).val := by rw [hσ]; ext; simp
  have h2 : d ∘ τ.symm = fun i => (b i).val := by rw [hτ]; ext; simp
  have h : d ∘ σ.symm = d ∘ τ.symm := Tuple.unique_monotone
    (by rw [h1]; exact fun _ _ hij => a.monotone hij)
    (by rw [h2]; exact fun _ _ hij => b.monotone hij)
  rw [h1, h2] at h
  exact OrderHom.ext _ _ (funext fun i => Fin.ext (congrFun h i))

/-- There is exactly one sorted tuple in the rectangle for each bounded monomial. -/
theorem existsUnique_rectTuple_of_bounded {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m - k) :
    ∃! a : RectTuple k m, d ∈ exponentOrbit (fun i => (a i).val) := by
  let a : RectTuple k m :=
    ⟨fun i => ⟨d (Tuple.sort d i), Nat.lt_succ_of_le (hd _)⟩,
      fun _ _ h => Tuple.monotone_sort d h⟩
  have ha : d ∈ exponentOrbit (fun i => (a i).val) := by
    refine mem_exponentOrbit.mpr ⟨(Tuple.sort d).symm, ?_⟩
    ext i
    change d i = d ((Tuple.sort d) ((Tuple.sort d).symm i))
    simp
  exact ⟨a, ha, fun _ hb => rectTuple_eq_of_mem_exponentOrbit hb ha⟩

/-- Distinct rearrangements each occur with coefficient one. -/
theorem coeff_monomialSymmValue (a : Fin k → ℕ) (d : Fin k →₀ ℕ) :
    coeff d (monomialSymmValue a (X : Fin k → MvPolynomial (Fin k) R)) =
      if (d : Fin k → ℕ) ∈ exponentOrbit a then 1 else 0 := by
  rw [monomialSymmValue, coeff_sum]
  have h (b : Fin k → ℕ) :
      (∏ i, (X i : MvPolynomial (Fin k) R) ^ b i) =
        monomial (Finsupp.equivFunOnFinite.symm b) (1 : R) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp
  simp only [h, coeff_monomial, Equiv.symm_apply_eq, Finset.sum_ite_eq']
  rfl

/-- A symmetric polynomial has constant coefficients on an exponent orbit. -/
theorem coeff_eq_of_mem_exponentOrbit {p : MvPolynomial (Fin k) R} (hp : p.IsSymmetric)
    {a : Fin k → ℕ} {d : Fin k →₀ ℕ} (hd : (d : Fin k → ℕ) ∈ exponentOrbit a) :
    coeff d p = coeff (Finsupp.equivFunOnFinite.symm a) p := by
  obtain ⟨σ, hσ⟩ := mem_exponentOrbit.mp hd
  have he : d = Finsupp.mapDomain σ.symm (Finsupp.equivFunOnFinite.symm a) := by
    ext i
    simpa [Finsupp.mapDomain_equiv_apply] using congrFun hσ i
  rw [he, ← hp σ.symm, coeff_rename_mapDomain _ σ.symm.injective, hp]


/-- Expand a bounded symmetric polynomial using just its sorted coefficients. -/
theorem eq_sum_monomialSymmValue [Fintype (RectTuple k m)] {p : MvPolynomial (Fin k) R}
    (hp : p.IsSymmetric) (hd : ∀ i, degreeOf i p ≤ m - k) :
    p = ∑ a : RectTuple k m,
      coeff (Finsupp.equivFunOnFinite.symm fun i => (a i).val) p •
        monomialSymmValue (fun i => (a i).val) (X : Fin k → MvPolynomial (Fin k) R) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomialSymmValue, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : ∀ i, d i ≤ m - k
  · obtain ⟨a, ha, hu⟩ := existsUnique_rectTuple_of_bounded h
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha]
    · exact coeff_eq_of_mem_exponentOrbit hp ha
    · exact fun b _ hba => ite_eq_right (fun hb => hba (hu b hb))
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      exact h (fun i => (monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans (hd i))
    · intro a _
      apply ite_eq_right
      intro ha
      obtain ⟨σ, hσ⟩ := mem_exponentOrbit.mp ha
      apply h
      intro i
      rw [show d i = (a (σ i)).val from congrFun hσ i]
      exact Nat.le_of_lt_succ (a (σ i)).isLt

variable {E : Type*} [CommRing E] [Algebra R E]

/-- Evaluation commutes with the finite sum over the orbit. -/
theorem aeval_monomialSymmValue (a : Fin k → ℕ) (x : Fin k → E) :
    MvPolynomial.aeval x (monomialSymmValue a (X : Fin k → MvPolynomial (Fin k) R)) =
      monomialSymmValue a x := by
  simp [monomialSymmValue]

/-- Linear independence of the evaluated orbit sums implies injectivity of
evaluation on symmetric polynomials of the prescribed individual degrees. -/
theorem eq_of_aeval_eq_monomialSymmValue (h : k ≤ m) {x : Fin k → E}
    (hli : LinearIndependent R (fun a : RectTuple k m =>
      monomialSymmValue (fun i => (a i).val) x))
    {p q : MvPolynomial (Fin k) R} (hp : p.IsSymmetric) (hq : q.IsSymmetric)
    (hdp : ∀ i, degreeOf i p ≤ m - k) (hdq : ∀ i, degreeOf i q ≤ m - k)
    (he : MvPolynomial.aeval x p = MvPolynomial.aeval x q) :
    p = q := by
  let _ : Finite (RectTuple k m) := Finite.of_equiv _ (tupleSubsetEquiv h).symm
  let _ := Fintype.ofFinite (RectTuple k m)
  rw [eq_sum_monomialSymmValue hp hdp, eq_sum_monomialSymmValue hq hdq] at he ⊢
  simp only [map_sum, map_smul, aeval_monomialSymmValue] at he
  have hc := Fintype.linearIndependent_iffₛ.mp hli _ _ he
  exact Finset.sum_congr rfl fun a _ => congrArg (· • _) (hc a)


/-- Every element of the span has a unique bounded symmetric representative
when the orbit sums are linearly independent. -/
theorem existsUnique_symmetric_of_mem_span (h : k ≤ m) {x : Fin k → E}
    (hli : LinearIndependent R (fun a : RectTuple k m =>
      monomialSymmValue (fun i => (a i).val) x)) {y : E}
    (hy : y ∈ Submodule.span R (Set.range (fun a : RectTuple k m =>
      monomialSymmValue (fun i => (a i).val) x))) :
    ∃! p : MvPolynomial (Fin k) R, p.IsSymmetric ∧
      (∀ i, degreeOf i p ≤ m - k) ∧ MvPolynomial.aeval x p = y := by
  let _ : Finite (RectTuple k m) := Finite.of_equiv _ (tupleSubsetEquiv h).symm
  let _ := Fintype.ofFinite (RectTuple k m)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hy
  let p : MvPolynomial (Fin k) R :=
    ∑ a : RectTuple k m, c a • monomialSymmValue (fun i => (a i).val) X
  have hp : p.IsSymmetric := by
    intro σ
    simp only [p, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have he : rename σ
        (monomialSymmValue (fun i => (a i).val) (X : Fin k → MvPolynomial (Fin k) R)) =
        monomialSymmValue (fun i => (a i).val) (X ∘ σ) := by
      simp [monomialSymmValue]
    exact he.trans (monomialSymmValue_comp _ _ _)
  have hd (i : Fin k) : degreeOf i p ≤ m - k := by
    rw [degreeOf_eq_sup]
    apply Finset.sup_le
    intro d hd
    by_contra hn
    apply mem_support_iff.mp hd
    unfold p
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [coeff_smul, coeff_monomialSymmValue, ite_eq_right, smul_zero]
    intro ha
    obtain ⟨σ, hσ⟩ := mem_exponentOrbit.mp ha
    apply hn
    change d i ≤ m - k
    rw [show d i = (a (σ i)).val from congrFun hσ i]
    exact Nat.le_of_lt_succ (a (σ i)).isLt
  have he : MvPolynomial.aeval x p = y := by
    simpa only [p, map_sum, map_smul, aeval_monomialSymmValue] using hc
  refine ⟨p, ⟨hp, hd, he⟩, ?_⟩
  rintro q ⟨hq, hdq, heq⟩
  exact eq_of_aeval_eq_monomialSymmValue h hli hq hp hdq hd (heq.trans he.symm)


/-- A basis whose images are the orbit sums supplies a unique representative
for every element of the source module. -/
theorem existsUnique_symmetric_of_basis (h : k ≤ m) {x : Fin k → E}
    {M : Type*} [AddCommGroup M] [Module R M] (f : M →ₗ[R] E)
    (hf : Function.Injective f) (b : Module.Basis (RectTuple k m) R M)
    (hb : ∀ a, f (b a) = monomialSymmValue (fun i => (a i).val) x) (y : M) :
    ∃! p : MvPolynomial (Fin k) R, p.IsSymmetric ∧
      (∀ i, degreeOf i p ≤ m - k) ∧ MvPolynomial.aeval x p = f y := by
  have he : f ∘ b = fun a : RectTuple k m =>
      monomialSymmValue (fun i => (a i).val) x := funext hb
  apply existsUnique_symmetric_of_mem_span h
  · rw [← he]
    exact b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  · rw [← he, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    exact ⟨y, rfl⟩

end RSFBase

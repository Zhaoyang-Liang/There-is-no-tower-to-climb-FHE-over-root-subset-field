import Artifact.Article.Encoding.TripleWeights
import Artifact.Article.Bases.InterpolationCoefficients
import Artifact.Article.Encoding.SlotArithmetic

/-! # Two coefficient bounds for conjugate-symmetric triple data -/

noncomputable section
namespace RSF
open RSFBase RootSubsetFields Set Matrix
open scoped ComplexConjugate

variable {m : ℕ} {v : Fin m → ℂ}

section Formulas

open Polynomial

/-- The cubic constraints use exactly the coefficients of the quotient
polynomial in the paper. -/
theorem tripleL_eq_quotient (hm : 2 ≤ m) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : Function.Injective v) (T : powersetCard (Fin m) 3) (j : Fin (m - 3 + 1)) :
    tripleL v T j = ((X ^ m - X + C (2 : ℂ)) / subsetPoly v T.val).coeff j.val := by
  rw [tripleL, subsetPoly_compl_eq_trinomial_div hm hr hv]

/-- The sign is negative for triples. The minor uses the unscaled Vandermonde. -/
theorem tripleC_eq_derivative (hm : 2 ≤ m) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (hv : Function.Injective v) (T : powersetCard (Fin m) 3) :
    tripleC v T = -(schurDelta 3 1 v T) ^ 2 /
      ∏ i ∈ T.val, (X ^ m - X + C (2 : ℂ)).derivative.eval (v i) := by
  simpa only [tripleC, schurDelta, Complex.ofReal_one, one_pow, one_mul] using
    inv_crossProduct_triple hm hr hv T

theorem tripleL_conj (hc : ∀ i, conj (v i) = v i.rev)
    (T : powersetCard (Fin m) 3) (j : Fin (m - 3 + 1)) :
    conj (tripleL v T j) = tripleL v (subsetConjugation 3 Fin.revPerm T) j := by
  have he : (subsetPoly v T.valᶜ).map (starRingEnd ℂ) =
      subsetPoly v (subsetConjugation 3 Fin.revPerm T).valᶜ := by
    simp only [subsetPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      hc, subsetConjugation_apply, powersetCard.val_map]
    refine Finset.prod_equiv Fin.revPerm (fun i => ?_) (fun _ _ => rfl)
    rw [Finset.mem_compl, Finset.mem_compl]
    exact not_congr (Finset.mem_map' Fin.revPerm.toEmbedding).symm
  rw [tripleL, tripleL, ← he, coeff_map]

theorem tripleC_conj (hc : ∀ i, conj (v i) = v i.rev) (T : powersetCard (Fin m) 3) :
    conj (tripleC v T) = tripleC v (subsetConjugation 3 Fin.revPerm T) := by
  have he : (starRingEnd ℂ) ∘ v = v ∘ Fin.revPerm := funext hc
  rw [tripleC, tripleC, map_inv₀, map_crossProduct, he, crossProduct_comp_equiv]
  rfl

end Formulas

/-- Largest Euclidean row length of the third compound of the inverse
unscaled Vandermonde matrix. -/
def tripleInvRowMax (h : 3 ≤ m) (v : Fin m → ℂ) : ℝ :=
  Finset.univ.sup' ⟨powersetCard.ofFinEmb 3 _ (Fin.castLEEmb h), Finset.mem_univ _⟩
    (fun J => Real.sqrt (∑ T, ‖compound 3 (vandermonde v)⁻¹ J T‖ ^ 2))

/-- Unscaled diagonal form of the inverse used in the Schur estimate. -/
theorem schurMatrix_inv_triple (h : 3 ≤ m) (hv : Function.Injective v) :
    (schurMatrix h v)⁻¹ = compound 3 (vandermonde v)⁻¹ * diagonal (schurDelta 3 1 v) := by
  rw [schurDelta_diagonal, Complex.ofReal_one, schurMatrix_inv h (one_ne_zero : (1 : ℂ) ≠ 0) hv,
    one_smul]

/-- Both inverses produce real coefficients exactly on the conjugate-symmetric
subspace. -/
theorem triple_inverse_real_iff (h : 3 ≤ m) (hv : Function.Injective v)
    (hc : ∀ i, conj (v i) = v i.rev) (y : powersetCard (Fin m) 3 → ℂ) :
    ((∀ J, (((monomialMatrix h v)⁻¹ *ᵥ y) J).im = 0) ↔
      ConjVector (subsetConjugation 3 Fin.revPerm) y) ∧
    ((∀ J, (((schurMatrix h v)⁻¹ *ᵥ y) J).im = 0) ↔
      ConjVector (subsetConjugation 3 Fin.revPerm) y) :=
  ⟨monomialMatrix_inverse_real_iff h hv hc y,
    inv_mulVec_real_iff_of_conj_rows _ (isUnit_det_schurMatrix h hv)
      (subsetConjugation 3 Fin.revPerm)
      (subsetConjugation_involutive 3 Fin.revPerm (fun i => Fin.rev_rev i)).surjective
      (conj_schurMatrix h hc) y⟩

section Bounds

variable (h : 3 ≤ m) (hv : Function.Injective v) (hc : ∀ i, conj (v i) = v i.rev)
    (D : Set (powersetCard (Fin m) 3)) [Fintype D]
    (hD : ∀ T, T ∈ D ↔ subsetConjugation 3 Fin.revPerm T ∉ D)
    (y : powersetCard (Fin m) 3 → ℂ) (hy : ConjVector (subsetConjugation 3 Fin.revPerm) y)
    (p : D → ℝ) (hp : ∀ T : D, ‖y T‖ ≤ p T)

include hv hc hD hy hp

/-- The monomial sup norm is controlled by the maximum column load on the
representatives. No factor depending on the orbit size of a monomial occurs. -/
theorem triple_monomial_bound :
    ‖(monomialMatrix h v)⁻¹ *ᵥ y‖ ≤ gainLoad (tripleA v D) p := by
  let _ : Nonempty (powersetCard (Fin m) 3) := ⟨powersetCard.ofFinEmb 3 _ (Fin.castLEEmb h)⟩
  have he := conj_inv_of_conj_rows (isUnit_det_monomialMatrix h hv)
    (subsetConjugation 3 Fin.revPerm) (conj_monomialMatrix h hv hc)
  exact norm_mulVec_triple_le_gainLoad _ (subsetConjugation 3 Fin.revPerm) D hD
    (fun J T => by rw [← he, Complex.norm_conj]) (tripleC v) (tripleL v)
    (fun J => (tupleSubsetEquiv h).symm J) (fun J T => monomialMatrix_inv_entry h hv J T.val)
    y (fun T => by rw [← hy T, Complex.norm_conj]) p hp

/-- The Schur sup norm uses one row norm and the paired, diagonally weighted
Euclidean input norm. -/
theorem triple_schur_bound :
    ‖(schurMatrix h v)⁻¹ *ᵥ y‖ ≤
      tripleInvRowMax h v * Real.sqrt (2 * ∑ T : D, ‖schurDelta 3 1 v T‖ ^ 2 * p T ^ 2) := by
  let _ : Nonempty (powersetCard (Fin m) 3) := ⟨powersetCard.ofFinEmb 3 _ (Fin.castLEEmb h)⟩
  rw [schurMatrix_inv_triple h hv]
  exact norm_mulVec_diagonal_reps_le _ (subsetConjugation 3 Fin.revPerm) D hD
    (schurDelta 3 1 v) y
    (fun T => by rw [schurDelta_triple_conj hc, norm_neg, Complex.norm_conj])
    (fun T => by rw [← hy T, Complex.norm_conj]) p hp

end Bounds

theorem tripleInvRowMax_pos (h : 3 ≤ m) (hv : Function.Injective v) :
    0 < tripleInvRowMax h v := by
  have hu := Matrix.isUnit_nonsing_inv_det _ (isUnit_det_schurMatrix h hv)
  rw [schurMatrix_inv_triple h hv, Matrix.det_mul] at hu
  let J := powersetCard.ofFinEmb 3 _ (Fin.castLEEmb h)
  exact (sqrt_sum_sq_row_pos (isUnit_of_mul_isUnit_left hu) J).trans_le
    (Finset.le_sup' (fun U => Real.sqrt (∑ T, ‖compound 3 (vandermonde v)⁻¹ U T‖ ^ 2))
      (Finset.mem_univ J))

/-- Both bounds for the integral change of basis, using the paper's choice
of representatives. The two interpolants have no imaginary parts. -/
theorem tripleCoefficientBounds (h : 3 ≤ m) (hev : Even m) (hv : Function.Injective v)
    (hc : ∀ i, conj (v i) = v i.rev)
    (R : Matrix (powersetCard (Fin m) 3) (powersetCard (Fin m) 3) ℤ)
    (hR : monomialMatrix h v = schurMatrix h v * R.map (algebraMap ℤ ℂ))
    [Fintype (tripleReps m)] (y : powersetCard (Fin m) 3 → ℂ)
    (hy : ConjVector (subsetConjugation 3 Fin.revPerm) y) (p : tripleReps m → ℝ)
    (hp : ∀ T : tripleReps m, ‖y T‖ ≤ p T) :
    let u := (schurMatrix h v * R.map (algebraMap ℤ ℂ))⁻¹ *ᵥ y
    let z := (schurMatrix h v)⁻¹ *ᵥ y
    ‖u‖ ≤ gainLoad (tripleA v (tripleReps m)) p ∧
    ‖z‖ ≤ tripleInvRowMax h v *
      Real.sqrt (2 * ∑ T : tripleReps m, ‖schurDelta 3 1 v T‖ ^ 2 * p T ^ 2) ∧
    (∀ J, (u J).im = 0) ∧ (∀ J, (z J).im = 0) := by
  rw [← hR]
  have he := triple_inverse_real_iff h hv hc y
  exact ⟨triple_monomial_bound h hv hc _ (tripleReps_iff hev) y hy p hp,
    triple_schur_bound h hv hc _ (tripleReps_iff hev) y hy p hp, he.1.mpr hy, he.2.mpr hy⟩

/-- Specialize to the actual integral bases of the coefficient order. The
enumeration, embeddings and integral basis change are supplied by the
trinomial evaluation theorem, with no matrix identities assumed. -/
theorem trinomial_tripleCoefficientBounds (h : 3 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (t : Fin 3 ↪ Roots (trinomial m))
    (ht : Finset.univ.map t = T) (j : (trinomial m).SplittingField →ₐ[ℚ] ℂ)
    [Fintype (tripleReps m)] :
    let f := trinomial m
    let A := coefficientRing (root f) T
    ∃ (g : Fin m ≃ Roots f) (B S : Module.Basis (powersetCard (Fin m) 3) ℤ A)
      (e : powersetCard (Fin m) 3 ≃ (rootField f T →ₐ[ℚ] ℂ)),
      let v := j ∘ root f ∘ g
      let R := S.toMatrix B
      (∀ i, conj (v i) = v i.rev) ∧
      (Matrix.of fun U J => e U (B J).val) = monomialMatrix h v ∧
      (Matrix.of fun U J => e U (S J).val) = schurMatrix h v ∧
      IsUnit R ∧ monomialMatrix h v = schurMatrix h v * R.map (algebraMap ℤ ℂ) ∧
      ∀ y : powersetCard (Fin m) 3 → ℂ, ConjVector (subsetConjugation 3 Fin.revPerm) y →
        ∀ p : tripleReps m → ℝ, (∀ U : tripleReps m, ‖y U‖ ≤ p U) →
          let u := (schurMatrix h v * R.map (algebraMap ℤ ℂ))⁻¹ *ᵥ y
          let z := (schurMatrix h v)⁻¹ *ᵥ y
          ‖u‖ ≤ gainLoad (tripleA v (tripleReps m)) p ∧
          ‖z‖ ≤ tripleInvRowMax h v *
            Real.sqrt (2 * ∑ U : tripleReps m, ‖schurDelta 3 1 v U‖ ^ 2 * p U ^ 2) ∧
          (∀ J, (u J).im = 0) ∧ (∀ J, (z J).im = 0) := by
  intro f A
  have hm : 2 ≤ m := by omega
  obtain ⟨g, hg⟩ := splittingFieldLabels hm hev j
  obtain ⟨b, s, e, _, _, hB, hS, _, hu, hR, _⟩ := trinomial_evaluationByMinors hm hev h T t ht g j
  let B := b.reindex (tupleSubsetEquiv h)
  let S := s.reindex (tupleSubsetEquiv h)
  let w := j ∘ root f ∘ g
  have hw : Function.Injective w := j.injective.comp ((distinct f).comp g.injective)
  have hc : ∀ i, conj (w i) = w i.rev := fun i => (hg i).1
  exact ⟨g, B, S, e, hc, hB, hS, hu, hR, tripleCoefficientBounds h hev hw hc (S.toMatrix B) hR⟩

/-- The unscaled minor is exactly the minor from the normalized transform
multiplied by the real factor m to the power three halves. -/
theorem tripleDelta_eq_normalized (h : 3 ≤ m) (v : Fin m → ℂ) (T : powersetCard (Fin m) 3) :
    schurDelta 3 1 v T =
      (((m : ℝ) ^ ((3:ℝ) / 2) : ℝ) : ℂ) * schurDelta 3 (Real.sqrt m)⁻¹ v T := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hne : (Real.sqrt m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hm).ne'
  have he : (m : ℝ) ^ ((3:ℝ) / 2) = (Real.sqrt m) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hm.le]
    norm_num
  rw [he, Complex.ofReal_pow, schurDelta, schurDelta, Complex.ofReal_one, one_pow,
    Complex.ofReal_inv, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hne)]

private theorem inv_entry_reps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsUnit M.det) (c : Equiv.Perm ι)
    (hc : ∀ i j, conj (M i j) = M (c i) j)
    (D : Set ι) [Fintype D] (hD : ∀ i, i ∈ D ↔ c i ∉ D) (y : ι → ℂ)
    (hy : ConjVector c y) (j : ι) :
    (M⁻¹ *ᵥ y) j = ((2 * ∑ i : D, (M⁻¹ j i * y i).re : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, mulVec, dotProduct, Complex.re_sum]
    refine sum_eq_twice_reps c D hD _ fun i => ?_
    rw [← conj_inv_of_conj_rows hM c hc, ← hy i, ← map_mul, Complex.conj_re]
  · rw [Complex.ofReal_im]
    exact (inv_mulVec_real_iff_of_conj_rows _ hM _ c.surjective hc y).mpr hy j

/-- Explicit real-coordinate formulas on representatives, including the
coefficient products and the third compound in the two bases. -/
theorem triple_inverse_reps (h : 3 ≤ m) (hv : Function.Injective v)
    (hc : ∀ i, conj (v i) = v i.rev)
    (D : Set (powersetCard (Fin m) 3)) [Fintype D]
    (hD : ∀ T, T ∈ D ↔ subsetConjugation 3 Fin.revPerm T ∉ D)
    (y : powersetCard (Fin m) 3 → ℂ) (hy : ConjVector (subsetConjugation 3 Fin.revPerm) y)
    (J : powersetCard (Fin m) 3) :
    ((monomialMatrix h v)⁻¹ *ᵥ y) J =
      ((2 * ∑ T : D, (tripleC v T *
        (∏ i : Fin 3, tripleL v T ((tupleSubsetEquiv h).symm J i)) * y T).re : ℝ) : ℂ) ∧
    ((schurMatrix h v)⁻¹ *ᵥ y) J =
      ((2 * ∑ T : D, (compound 3 (vandermonde v)⁻¹ J T * schurDelta 3 1 v T * y T).re : ℝ) : ℂ) := by
  constructor
  · rw [inv_entry_reps (isUnit_det_monomialMatrix h hv) (subsetConjugation 3 Fin.revPerm)
      (conj_monomialMatrix h hv hc) D hD y hy J]
    simp only [monomialMatrix_inv_entry h hv, tripleC, tripleL]
  · rw [inv_entry_reps (isUnit_det_schurMatrix h hv) (subsetConjugation 3 Fin.revPerm)
      (conj_schurMatrix h hc) D hD y hy J]
    simp only [schurMatrix_inv_triple h hv, Matrix.mul_diagonal]

end RSF

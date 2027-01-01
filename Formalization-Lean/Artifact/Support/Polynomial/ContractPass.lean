import Artifact.Support.Polynomial.BoxConvolution

/-! # Factoring one axis out of a reduced convolution -/

noncomputable section
namespace RSFBase
open scoped Polynomial

variable {k m : ℕ} {B ι : Type*} [Fintype B] [Fintype ι]

/-- Apply a matrix to the first index of a coefficient array. -/
def contractFirst (L : Matrix (Fin m) (Fin m) ℤ)
    (D : (Fin (k + 1) → Fin m) → ℤ) (x : Fin (k + 1) → Fin m) : ℤ :=
  ∑ l, L (x 0) l * D (Fin.cons l (Fin.tail x))

/-- For each input column l and block r, multiply the key along the first
axis by the column polynomial, reduce that variable, and sum over b.
The remaining k exponents q are unchanged. -/
def contractOffline (f : ℤ[X]) (L : B → Matrix (Fin m) (Fin m) ℤ)
    (K : B → ι → (Fin (k + 1) → Fin m) → ℤ)
    (r : ι) (l u : Fin m) (q : Fin k → Fin m) : ℤ :=
  ∑ z : B × Fin m × Fin m, L z.1 z.2.1 l * K z.1 r (Fin.cons z.2.2 q) *
    reductionEntry f z.2.1 z.2.2 u

/-- Combine the precomputed array with the input slices. Only the final k
variables participate in this convolution. -/
def contractOnline (f : ℤ[X]) (W : ι → Fin m → Fin m → (Fin k → Fin m) → ℤ)
    (D : ι → (Fin (k + 1) → Fin m) → ℤ) (x : Fin (k + 1) → Fin m) : ℤ :=
  ∑ r, ∑ z : Fin m × (Fin k → Fin m) × (Fin k → Fin m),
    D r (Fin.cons z.1 z.2.1) * W r z.1 (x 0) z.2.2 *
      ∏ i : Fin k, reductionEntry f (z.2.1 i) (z.2.2 i) (x i.succ)

private def contractIndices (B : Type*) (m k : ℕ) :
    ((Fin m × (Fin k → Fin m) × (Fin k → Fin m)) × (B × Fin m × Fin m)) ≃
    ((B × (Fin (k + 1) → Fin m) × (Fin (k + 1) → Fin m)) × Fin m) where
  toFun := fun ⟨⟨l, p, q⟩, b, i, j⟩ => ((b, Fin.cons i p, Fin.cons j q), l)
  invFun := fun ⟨⟨b, p, q⟩, l⟩ => ((l, Fin.tail p, Fin.tail q), b, p 0, q 0)
  left_inv := by rintro ⟨⟨l, p, q⟩, b, i, j⟩; simp
  right_inv := by rintro ⟨⟨b, p, q⟩, l⟩; simp

/-- Preprocessing and a k-dimensional convolution give the first-axis
contribution to the original (k+1)-dimensional products. -/
theorem contractOnline_eq (f : ℤ[X]) (L : B → Matrix (Fin m) (Fin m) ℤ)
    (K : B → ι → (Fin (k + 1) → Fin m) → ℤ)
    (D : ι → (Fin (k + 1) → Fin m) → ℤ) (x : Fin (k + 1) → Fin m) :
    contractOnline f (contractOffline f L K) D x =
      ∑ r, ∑ b, boxConvolution f (contractFirst (L b) (D r)) (K b r) x := by
  rw [contractOnline]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [contractOffline, boxConvolution, contractFirst, Finset.mul_sum, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (contractIndices B m k) _ _ ?_
  rintro ⟨⟨l, p, q⟩, b, i, j⟩
  simp only [contractIndices, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.tail_cons]
  ring

/-- Coefficients in order of increasing degree. -/
def linePolynomial (v : Fin m → ℤ) : ℤ[X] :=
  ∑ i, Polynomial.C (v i) * Polynomial.X ^ i.val

omit [Fintype ι] in
/-- For fixed exponents of the other variables, preprocessing is exactly
univariate multiplication by the corresponding column polynomial. -/
theorem contractOffline_eq_coeff (f : ℤ[X]) (L : B → Matrix (Fin m) (Fin m) ℤ)
    (K : B → ι → (Fin (k + 1) → Fin m) → ℤ) (r : ι) (l u : Fin m) (q : Fin k → Fin m) :
    contractOffline f L K r l u q =
      ((∑ b, linePolynomial (fun j => K b r (Fin.cons j q)) *
        linePolynomial (fun i => L b i l)) %ₘ f).coeff u.val := by
  rw [contractOffline, Fintype.sum_prod_type, ← Polynomial.modByMonicHom_apply,
    map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, mul_comm, linePolynomial, linePolynomial, Finset.sum_mul, map_sum,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, ← Polynomial.smul_eq_C_mul,
    map_smul, Polynomial.coeff_smul, smul_eq_mul, Polynomial.modByMonicHom_apply]
  rfl

private theorem degreeOf_gridPolynomial_lt (hm : 0 < m) (A : (Fin k → Fin m) → ℤ)
    (i : Fin k) : MvPolynomial.degreeOf i (gridPolynomial A) < m := by
  refine (MvPolynomial.degreeOf_lt_iff hm).mpr fun d hd => ?_
  rw [gridPolynomial] at hd
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  have he := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
  rw [he]
  exact (t i).isLt

/-- For three original variables every product here has only two variables. -/
theorem contractOnline_eq_gridReduce (f : ℤ[X])
    (W : ι → Fin m → Fin m → (Fin k → Fin m) → ℤ)
    (D : ι → (Fin (k + 1) → Fin m) → ℤ) (x : Fin (k + 1) → Fin m) :
    contractOnline f W D x =
      ∑ r, ∑ l, gridCoeffs m (gridReduce f
        (gridPolynomial (W r l (x 0)) * gridPolynomial (fun p => D r (Fin.cons l p)))) (Fin.tail x) := by
  have hm := Fin.pos (x 0)
  rw [contractOnline]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, gridCoeffs_gridReduce_mul f _ _ (degreeOf_gridPolynomial_lt hm _)
    (degreeOf_gridPolynomial_lt hm _), gridCoeffs_gridPolynomial, gridCoeffs_gridPolynomial]
  rfl

end RSFBase

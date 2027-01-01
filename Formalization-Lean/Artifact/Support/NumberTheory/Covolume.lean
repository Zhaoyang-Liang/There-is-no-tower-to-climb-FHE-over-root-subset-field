import Artifact.Support.NumberTheory.TraceDualEmbeddings
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Covolumes, normalized duals and representative complex coordinates -/

noncomputable section
namespace RSFBase
open Module Matrix
open scoped nonZeroDivisors Pointwise ComplexConjugate Matrix

variable {ι τ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
    [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- Ordinary real inner product on the real and imaginary coordinates. -/
def coordinatePairing (v w : τ → ℂ) : ℝ :=
  ∑ t, ((v t).re * (w t).re + (v t).im * (w t).im)

theorem coordinatePairing_eq_re (v w : τ → ℂ) :
    coordinatePairing v w = (∑ t, v t * conj (w t)).re := by
  simp [coordinatePairing, Complex.re_sum, Complex.mul_re]

/-- Real Gram matrix for a family of embeddings, possibly just representatives. -/
def coordinateGram (f : τ → K →ₐ[ℚ] ℂ) (u : ι → K) : Matrix ι ι ℝ :=
  Matrix.of fun i j => coordinatePairing (fun t => f t (u j)) (fun t => f t (u i))

/-- Real Gram matrix of a basis of an order, using every embedding. -/
def orderGram (A : Subalgebra ℤ K) (b : Basis ι ℤ A) : Matrix ι ι ℝ :=
  coordinateGram (fun σ : K →ₐ[ℚ] ℂ => σ) (fun i => (b i).val)

/-- The covolume of a lattice with basis Gram matrix G. -/
def gramCovolume (G : Matrix ι ι ℝ) : ℝ := Real.sqrt G.det

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateGram_eq_orderGram (e : τ ≃ (K →ₐ[ℚ] ℂ)) (A : Subalgebra ℤ K)
    (b : Basis ι ℤ A) :
    coordinateGram e (fun i => (b i).val) = orderGram A b := by
  ext i j
  exact e.sum_comp (fun σ => (σ (b j).val).re * (σ (b i).val).re +
    (σ (b j).val).im * (σ (b i).val).im)

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℚ K] in
theorem coordinateGram_map (e : τ ≃ (K →ₐ[ℚ] ℂ)) (u : ι → K) :
    (coordinateGram e u).map Complex.ofRealHom = (embeddingMatrix e u)ᴴ * embeddingMatrix e u := by
  ext i j
  rw [Matrix.map_apply, coordinateGram, Matrix.of_apply, coordinatePairing_eq_re, Matrix.mul_apply]
  change (((∑ t, e t (u j) * conj (e t (u i))).re : ℝ) : ℂ) = _
  rw [pairing_real_of_mem_realSpace e (embeddings_mem_realSpace e (u j))
    (embeddings_mem_realSpace e (u i))]
  apply Finset.sum_congr rfl
  intro t _
  exact mul_comm _ _

omit [DecidableEq ι] [FiniteDimensional ℚ K] in
theorem orderBasis_card (A : Subalgebra ℤ K) [IsFractionRing A K] (b : Basis ι ℤ A) :
    Fintype.card ι = Module.finrank ℚ K := by
  let _ : Module.Finite ℤ A := Module.Finite.of_basis b
  exact (Module.finrank_eq_card_basis (b.localizationLocalization ℚ ℤ⁰ K)).symm

/-- The real Gram determinant equals the absolute value of the order discriminant. -/
theorem orderGram_det (A : Subalgebra ℤ K) [IsFractionRing A K] (b : Basis ι ℤ A) :
    (orderGram A b).det = |(Algebra.discr ℤ b : ℝ)| := by
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    ((orderBasis_card A b).trans (AlgHom.card ℚ K ℂ).symm)
  let u : ι → K := fun i => (b i).val
  let U := embeddingMatrix e u
  have hd : (Algebra.discr ℤ b : ℂ) = U.det ^ 2 := order_discr_eq_sq_det A b e
  have hn : ‖U.det‖ ^ 2 = |(Algebra.discr ℤ b : ℝ)| := by
    rw [← norm_pow, ← hd, Complex.norm_intCast]
  apply Complex.ofReal_injective
  change Complex.ofRealHom (orderGram A b).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← coordinateGram_eq_orderGram e,
    coordinateGram_map, Matrix.det_mul, Matrix.det_conjTranspose, ← hn, Complex.ofReal_pow]
  exact Complex.conj_mul' U.det

/-- Dividing the inner product by a divides covolume by a^(rank/2). -/
theorem gramCovolume_div (G : Matrix ι ι ℝ) {a : ℝ} (ha : 0 < a) :
    gramCovolume (a⁻¹ • G) = gramCovolume G / a ^ ((Fintype.card ι : ℝ) / 2) := by
  rw [gramCovolume, gramCovolume, Matrix.det_smul, inv_pow, ← div_eq_inv_mul,
    Real.sqrt_div' _ (pow_nonneg ha.le _)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul ha.le, mul_one_div]

/-- Nth root of the covolume after normalizing the metric in dimension N. -/
theorem normalized_gramCovolume_root (G : Matrix ι ι ℝ) (hG : 0 ≤ G.det)
    {N : ℕ} (hcard : Fintype.card ι = N) (hN : 0 < N) :
    gramCovolume ((N : ℝ)⁻¹ • G) ^ ((N : ℝ)⁻¹) =
      G.det ^ (1 / (2 * (N : ℝ))) / Real.sqrt N := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn : (N : ℝ) ≠ 0 := hp.ne'
  rw [gramCovolume_div G hp, hcard, gramCovolume,
    Real.div_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hp.le _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hG, ← Real.rpow_mul hp.le,
    show (N : ℝ) / 2 * (N : ℝ)⁻¹ = 1 / 2 by field_simp,
    show (1 : ℝ) / 2 * (N : ℝ)⁻¹ = 1 / (2 * (N : ℝ)) by field_simp,
    Real.sqrt_eq_rpow]

theorem coordinatePairing_smul_right (v w : τ → ℂ) (a : ℝ) :
    coordinatePairing v (a • w) = a * coordinatePairing v w := by
  rw [coordinatePairing, coordinatePairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
  ring

omit [FiniteDimensional ℚ K] [Fintype τ] in
theorem realSpace_smul (e : τ ≃ (K →ₐ[ℚ] ℂ)) {v : τ → ℂ}
    (hv : v ∈ embeddingRealSpace e) (a : ℝ) : a • v ∈ embeddingRealSpace e := by
  intro t
  rw [Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul, hv t,
    map_mul, Complex.conj_ofReal]

/-- The Euclidean dual inside H when the real inner product is divided by N. -/
def averagedOrderEuclideanDual (e : τ ≃ (K →ₐ[ℚ] ℂ)) (A : Subalgebra ℤ K)
    (N : ℕ) : Set (τ → ℂ) :=
  {v | v ∈ embeddingRealSpace e ∧
    ∀ x : A, ∃ n : ℤ, (n : ℝ) = coordinatePairing (fun t => e t x.val) v / N}

omit [FiniteDimensional ℚ K] in
theorem averagedOrderEuclideanDual_eq_smul (e : τ ≃ (K →ₐ[ℚ] ℂ)) (A : Subalgebra ℤ K)
    {N : ℕ} (hN : 0 < N) :
    averagedOrderEuclideanDual e A N = (N : ℝ) • orderEuclideanDual e A := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext z
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨hz, hi⟩
    refine ⟨(N : ℝ)⁻¹ • z, ⟨realSpace_smul e hz _, fun x => ?_⟩, smul_inv_smul₀ hn z⟩
    obtain ⟨n, hn⟩ := hi x
    refine ⟨n, ?_⟩
    rw [hn, ← coordinatePairing_eq_re, coordinatePairing_smul_right, div_eq_inv_mul]
  · rintro ⟨v, ⟨hv, hi⟩, rfl⟩
    refine ⟨realSpace_smul e hv _, fun x => ?_⟩
    rw [coordinatePairing_smul_right, mul_div_cancel_left₀ _ hn, coordinatePairing_eq_re]
    exact hi x

/-- Normalization changes only the Euclidean factor. The same trace dual
enters the formula for either choice of metric. -/
theorem averagedOrderEuclideanDual_eq_conj_traceDual (e : τ ≃ (K →ₐ[ℚ] ℂ))
    (A : Subalgebra ℤ K) [IsFractionRing A K] (b : Basis ι ℤ A)
    {N : ℕ} (hN : 0 < N) :
    averagedOrderEuclideanDual e A N =
      (N : ℝ) • ((fun (y : K) t => conj (e t y)) '' orderTraceDual A) := by
  rw [averagedOrderEuclideanDual_eq_smul e A hN, orderEuclideanDual_eq_conj_traceDual e A b]

/-- Ordinary real and imaginary coordinates give the sum of squared complex norms. -/
theorem coordinatePairing_self (v : τ → ℂ) :
    coordinatePairing v v = ∑ t, ‖v t‖ ^ 2 := by
  unfold coordinatePairing
  apply Finset.sum_congr rfl
  intro t _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- Keeping one representative from every conjugate pair divides the
real inner product by two. -/
theorem representative_pairing {v w : τ × Bool → ℂ}
    (hv : ∀ t, v (t, true) = conj (v (t, false)))
    (hw : ∀ t, w (t, true) = conj (w (t, false))) :
    coordinatePairing (fun t => v (t, false)) (fun t => w (t, false)) =
      coordinatePairing v w / 2 := by
  rw [coordinatePairing, coordinatePairing, Fintype.sum_prod_type, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fintype.sum_bool, hv, hw, Complex.conj_re, Complex.conj_im, neg_mul_neg]
  ring

omit [FiniteDimensional ℚ K] in
theorem representative_norm_sq (e : τ × Bool ≃ (K →ₐ[ℚ] ℂ))
    (he : ∀ t, (starRingEnd ℂ).toRatAlgHom.comp (e (t, false)) = e (t, true))
    (v : τ × Bool → ℂ) (hv : v ∈ embeddingRealSpace e) :
    ∑ t, ‖v (t, false)‖ ^ 2 = (∑ t, ‖v t‖ ^ 2) / 2 := by
  have h (t : τ) : v (t, true) = conj (v (t, false)) := by
    have hi := hv (t, false)
    rw [conjugateLabel, he, e.symm_apply_apply] at hi
    exact hi
  simpa only [coordinatePairing_self] using representative_pairing h h

omit [Fintype ι] [DecidableEq ι] in
theorem representative_gram (e : τ × Bool ≃ (K →ₐ[ℚ] ℂ))
    (he : ∀ t, (starRingEnd ℂ).toRatAlgHom.comp (e (t, false)) = e (t, true))
    (A : Subalgebra ℤ K) (b : Basis ι ℤ A) :
    coordinateGram (fun t => e (t, false)) (fun i => (b i).val) =
      (2 : ℝ)⁻¹ • orderGram A b := by
  have hc (x : K) (t : τ) : e (t, true) x = conj (e (t, false) x) := by
    rw [← he]
    rfl
  rw [← coordinateGram_eq_orderGram e]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact representative_pairing (v := fun t => e t (b j).val) (w := fun t => e t (b i).val)
    (hc _) (hc _)

theorem representative_covolume (e : τ × Bool ≃ (K →ₐ[ℚ] ℂ))
    (he : ∀ t, (starRingEnd ℂ).toRatAlgHom.comp (e (t, false)) = e (t, true))
    (A : Subalgebra ℤ K) (b : Basis ι ℤ A) :
    gramCovolume (coordinateGram (fun t => e (t, false)) (fun i => (b i).val)) =
      gramCovolume (orderGram A b) / (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := by
  rw [representative_gram e he A b, gramCovolume_div _ (by norm_num : (0 : ℝ) < 2)]

end RSFBase

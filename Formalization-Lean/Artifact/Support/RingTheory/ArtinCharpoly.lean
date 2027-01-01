import Artifact.Support.LinearAlgebra.CharpolyBlocks
import Artifact.Support.RingTheory.ArtinProduct
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Reading local dimensions from a characteristic polynomial factorization -/

noncomputable section
namespace RSFBase
open Module Polynomial

variable {B F L : Type*} [CommRing B] [IsArtinianRing B] [Field L]

/-- The element that projects to one at a specified local factor and to zero elsewhere. -/
def artinIndicator (i : MaximalSpectrum B) : B := by
  classical
  exact (artinProductEquiv B).symm (fun j => if j = i then 1 else 0)

theorem artinIndicator_proj [DecidableEq (MaximalSpectrum B)] (i j : MaximalSpectrum B) :
    artinProductEquiv B (artinIndicator i) j = if j = i then 1 else 0 := by
  unfold artinIndicator
  rw [AlgEquiv.apply_symm_apply]
  split <;> simp_all

theorem artinIndicator_idempotent (i : MaximalSpectrum B) :
    IsIdempotentElem (artinIndicator i) := by
  classical
  unfold IsIdempotentElem
  apply (artinProductEquiv B).injective
  rw [map_mul]
  funext j
  rw [Pi.mul_apply, artinIndicator_proj]
  split <;> simp

/-- A field-valued point takes the indicator to one exactly when it lies
over the specified maximal ideal. -/
theorem artinIndicator_eq_one_iff (i : MaximalSpectrum B) (φ : B →+* L) :
    φ (artinIndicator i) = 1 ↔ RingHom.ker φ = i.asIdeal := by
  classical
  let j : MaximalSpectrum B :=
    ⟨RingHom.ker φ, (IsArtinianRing.isPrime_iff_isMaximal _).mp (RingHom.ker_isPrime φ)⟩
  have h (x : B) (hx : artinProductEquiv B x j = 0) : φ x = 0 :=
    RingHom.mem_ker.mp (Ideal.pow_le_self (NeZero.ne (artinExponent B))
      (Ideal.Quotient.eq_zero_iff_mem.mp hx) : x ∈ j.asIdeal)
  by_cases he : j = i
  · refine iff_of_true ?_ (congrArg MaximalSpectrum.asIdeal he)
    rw [← sub_eq_zero, ← map_one φ, ← map_sub]
    apply h
    rw [map_sub, Pi.sub_apply, artinIndicator_proj, ite_eq_left he,
      map_one, Pi.one_apply, sub_self]
  · have hz := h (artinIndicator i) (by rw [artinIndicator_proj, ite_eq_right he])
    exact iff_of_false (by rw [hz]; exact zero_ne_one) (fun eq => he (MaximalSpectrum.ext eq))

/-- Multiplicities of coincident linear factors add, including when some
of the exponents vanish. -/
theorem rootMultiplicity_prod_linear_pow {τ : Type*} [DecidableEq L]
    (s : Finset τ) (a : L) (v : τ → L) (n : τ → ℕ) :
    rootMultiplicity a (∏ t ∈ s, (X - C (v t)) ^ n t) =
      ∑ t ∈ s, if v t = a then n t else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def])
  | @insert t s hts ih =>
    have hn : (∏ i ∈ s, (X - C (v i)) ^ n i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)
    rw [Finset.prod_insert hts, Finset.sum_insert hts,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hn), ih]
    congr 1
    by_cases h : v t = a
    · rw [ite_eq_left h, h, rootMultiplicity_X_sub_C_pow]
    · rw [ite_eq_right h]
      exact rootMultiplicity_eq_zero (by
        rw [Polynomial.IsRoot.def, eval_pow, eval_sub, eval_X, eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h)))

variable [Field F] [Algebra F B] [FiniteDimensional F B] [Algebra F L]
variable {N τ : Type*} [Fintype N] [DecidableEq N] [Fintype τ]

/-- The multiplicity of one for multiplication by the projection idempotent
is the dimension of its local factor. -/
theorem artinIndicator_rootMultiplicity (b : Basis N F B) (i : MaximalSpectrum B) :
    rootMultiplicity (1 : L) ((Algebra.leftMulMatrix b (artinIndicator i)).map
      (algebraMap F L)).charpoly =
      finrank F (B ⧸ i.asIdeal ^ artinExponent B) := by
  classical
  let _ := Fintype.ofFinite (MaximalSpectrum B)
  let A (j : MaximalSpectrum B) := B ⧸ j.asIdeal ^ artinExponent B
  let d (j : MaximalSpectrum B) := finBasis F (A j)
  let e := (artinProductEquiv B).restrictScalars F
  let v (j : MaximalSpectrum B) : L := if j = i then 1 else 0
  let n (j : MaximalSpectrum B) := finrank F (A j)
  have hprod : ((Algebra.leftMulMatrix b (artinIndicator i)).map (algebraMap F L)).charpoly =
      ∏ j, (X - C (v j)) ^ n j := by
    have he := charpoly_sum_smul_leftMulMatrix_pi e b d
      (fun _ : Unit => artinIndicator i) (fun _ => (1 : L))
    simp only [Fintype.sum_unique, one_smul] at he
    rw [he]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : e (artinIndicator i) j = if j = i then 1 else 0 := artinIndicator_proj i j
    rw [hj]
    unfold v n
    by_cases hij : j = i
    · rw [ite_eq_left hij, ite_eq_left hij, map_one, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.charpoly_one, Fintype.card_fin, map_one]
    · rw [ite_eq_right hij, ite_eq_right hij, map_zero, Matrix.map_zero _ (map_zero _),
        Matrix.charpoly_zero, Fintype.card_fin, map_zero, sub_zero]
  rw [hprod, rootMultiplicity_prod_linear_pow]
  rw [Finset.sum_eq_single i]
  · simp [v, n, A]
  · intro j _ hji
    simp [v, hji]
  · simp

/-- A product formula for the characteristic polynomials of multiplication
counts the dimension of each local factor by its field-valued points, with repetitions. -/
theorem artinFactor_finrank_eq_ncard (b : Basis N F B) (ρ : τ → (B →+* L))
    (hρ : ∀ x : B, ((Algebra.leftMulMatrix b x).map (algebraMap F L)).charpoly =
      ∏ t, (X - C (ρ t x))) (i : MaximalSpectrum B) :
    finrank F (B ⧸ i.asIdeal ^ artinExponent B) =
      {t | RingHom.ker (ρ t) = i.asIdeal}.ncard := by
  classical
  rw [← artinIndicator_rootMultiplicity (L := L) b i, hρ]
  have h := rootMultiplicity_prod_linear_pow Finset.univ (1 : L)
    (fun t => ρ t (artinIndicator i)) (fun _ => 1)
  simp only [pow_one, artinIndicator_eq_one_iff, Finset.sum_boole, Nat.cast_id] at h
  rw [h, Set.ncard_eq_toFinset_card]
  congr 1
  ext t
  simp

end RSFBase

import Artifact.Support.LinearAlgebra.SchurValue
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Fin.Tuple.Sort

/-! # Alternants and elementary symmetric functions -/

noncomputable section
namespace RSFBase
open Matrix

variable {k m : ℕ}

/-- The generalized Vandermonde determinant with exponent vector d. -/
def alternant {E : Type*} [CommRing E] (d : Fin k → ℕ) (x : Fin k → E) : E :=
  (Matrix.of fun i j => x i ^ d j).det

/-- Alternant normalized by the ordinary Vandermonde determinant. -/
def alternantRatio {E : Type*} [Field E] (d : Fin k → ℕ) (x : Fin k → E) : E :=
  alternant d x / (vandermonde x).det

/-- Multiplication by the j-th elementary symmetric function shifts one power
in each of j selected columns. The identity holds without distinctness. -/
theorem esymm_mul_alternant {E : Type*} [CommRing E] (d : Fin k → ℕ) (x : Fin k → E)
    (j : ℕ) :
    (Finset.univ.val.map x).esymm j * alternant d x =
      ∑ s ∈ Finset.univ.powersetCard j,
        alternant (fun i => d i + if i ∈ s then 1 else 0) x := by
  simp only [alternant, Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ.powersetCard j)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he : (Finset.univ.val.map x).esymm j =
      ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, x (σ i) := by
    rw [← Finset.esymm_map_val (fun i => x (σ i)) Finset.univ j]
    have h := congrArg Finset.val (Finset.map_univ_equiv σ)
    simpa only [Finset.map_val, Multiset.map_map, Function.comp_def, Equiv.coe_toEmbedding] using
      (congrArg (fun s => (s.map x).esymm j) h.symm)
  rw [he, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : ∏ i, x (σ i) ^ (d i + if i ∈ s then 1 else 0) =
      (∏ i, x (σ i) ^ d i) * ∏ i ∈ s, x (σ i) := by
    simp only [pow_add, Finset.prod_mul_distrib]
    simp [apply_ite, Finset.prod_ite_mem]
  rw [hs]
  ac_rfl

variable {E : Type*} [Field E]

theorem esymm_mul_alternantRatio (d : Fin k → ℕ) (x : Fin k → E) (j : ℕ) :
    (Finset.univ.val.map x).esymm j * alternantRatio d x =
      ∑ s ∈ Finset.univ.powersetCard j,
        alternantRatio (fun i => d i + if i ∈ s then 1 else 0) x := by
  simp only [alternantRatio]
  rw [← mul_div_assoc, esymm_mul_alternant]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem alternantRatio_perm (d : Fin k → ℕ) (x : Fin k → E) (σ : Equiv.Perm (Fin k)) :
    alternantRatio (d ∘ σ) x = (Equiv.Perm.sign σ : ℤ) • alternantRatio d x := by
  let M : Matrix (Fin k) (Fin k) E := Matrix.of fun i j => x i ^ d j
  change (M.submatrix id σ).det / _ = _ • (M.det / _)
  rw [Matrix.det_permute', zsmul_eq_mul, mul_div_assoc]

/-- Repeated exponents give zero. Otherwise sorting gives a unique increasing
sequence and hence a rectangular tuple, with the sign of the sorting permutation. -/
theorem alternantRatio_sort (h : k ≤ m) (d : Fin k → ℕ)
    (hd : ∀ i, d i < m) (x : Fin k → E) :
    alternantRatio d x = 0 ∨
      ∃ (a : RectTuple k m) (σ : Equiv.Perm (Fin k)),
        (∀ i, d (σ i) = (a i).val + i.val) ∧
        alternantRatio d x = (Equiv.Perm.sign σ : ℤ) • schurValue a x := by
  by_cases hinj : Function.Injective d
  · right
    let σ := Tuple.sort d
    have hs : StrictMono (d ∘ σ) :=
      (Tuple.monotone_sort d).strictMono_of_injective (hinj.comp σ.injective)
    let e : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono
      (fun i => ⟨d (σ i), hd _⟩) (fun _ _ hij => hs hij)
    obtain ⟨a, ha⟩ := (shiftTupleEquiv h).surjective e
    have he (i : Fin k) : d (σ i) = (a i).val + i.val :=
      congrArg (fun f : Fin k ↪o Fin m => (f i).val) ha.symm
    refine ⟨a, σ, he, ?_⟩
    have hd' : d ∘ σ = fun i => (a i).val + i.val := funext he
    have heq := alternantRatio_perm (d ∘ σ) x σ⁻¹
    rw [Equiv.Perm.sign_inv, Function.comp_assoc, Equiv.Perm.inv_def,
      Equiv.self_comp_symm, Function.comp_id, hd'] at heq
    exact heq
  · left
    obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hinj
    rw [alternantRatio, alternant, Matrix.det_zero_of_column_eq hij
      (by intro r; simp only [Matrix.of_apply, he]), zero_div]

end RSFBase

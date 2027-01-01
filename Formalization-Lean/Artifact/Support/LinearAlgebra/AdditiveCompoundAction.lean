import Artifact.Support.LinearAlgebra.AdditiveCompoundWeights
import Artifact.Support.LinearAlgebra.SlotConjugation

/-! # Integer additive compounds acting in an integral basis -/

noncomputable section
namespace RSFBase
open Set Matrix Module

variable {I R F : Type*} [Fintype I] [LinearOrder I] [CommRing R] [Field F] {k : ℕ}

/-- Apply an integer additive compound to the coordinate vector in a fixed integral basis. -/
def additiveCompoundMap (b : Basis (powersetCard I k) ℤ R) (A : Matrix I I ℤ) : R →ₗ[ℤ] R :=
  Matrix.toLin b b (additiveCompound k A)

private theorem basis_eval_mulVec {J : Type*} [Fintype J] (b : Basis J ℤ R)
    (e : J → R →+* F) {S : Matrix J J F} (hS : ∀ U V, S U V = e U (b V))
    (x : J → ℤ) (U : J) :
    e U (∑ V, x V • b V) = (S *ᵥ (fun V => (x V : F))) U := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [map_zsmul, zsmul_eq_mul, ← hS, mul_comm]

/-- An intertwining equation over the field suffices for exact evaluation
of the integral operator. No invertibility of the evaluation matrix is needed. -/
theorem additiveCompoundMap_eval (b : Basis (powersetCard I k) ℤ R)
    (e : powersetCard I k → R →+* F)
    {S : Matrix (powersetCard I k) (powersetCard I k) F}
    {δ : powersetCard I k → F} {W A' : Matrix I I F} {A : Matrix I I ℤ} {c : F}
    (he : ∀ U V, S U V = e U (b V)) (hS : diagonal δ * S = compound k (c • W))
    (hδ : ∀ U, δ U ≠ 0) (hA : W * A.map (algebraMap ℤ F) = A' * W)
    (x : R) (U : powersetCard I k) :
    e U (additiveCompoundMap b A x) =
      ((scaledAdditiveCompound δ A') *ᵥ fun V => e V x) U := by
  let v : powersetCard I k → F := fun V => (b.repr x V : F)
  have hv : (fun V => e V x) = S *ᵥ v := by
    funext V
    exact (congrArg (e V) (b.sum_repr x).symm).trans (basis_eval_mulVec b e he _ V)
  have hm : (fun V => (((additiveCompound k A) *ᵥ (b.repr x)) V : F)) =
      additiveCompound k (A.map (algebraMap ℤ F)) *ᵥ v := by
    funext V
    rw [additiveCompound_map]
    simp [Matrix.mulVec, dotProduct, v]
  rw [additiveCompoundMap, Matrix.toLin_apply, basis_eval_mulVec b e he, hm, hv,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, additiveCompound_slot hA hS hδ]
  rfl

/-- Integer matrices in an integral basis satisfy the recovery identity as
soon as the corresponding single-replacement evaluations have a power expansion. -/
theorem additiveCompoundMap_recover {B : Type*} [Fintype B]
    (b : Basis (powersetCard I k) ℤ R) (e : powersetCard I k → R →+* F)
    (hinj : Function.Injective fun z => fun U => e U z)
    {S : Matrix (powersetCard I k) (powersetCard I k) F}
    {δ : powersetCard I k → F} {W A Z' : Matrix I I F} {X M Z : Matrix I I ℤ} {c : F}
    {α : I → F} (he : ∀ U V, S U V = e U (b V))
    (hS : diagonal δ * S = compound k (c • W)) (hδ : ∀ U, δ U ≠ 0)
    (hX : W * X.map (algebraMap ℤ F) = diagonal α * W)
    (hM : W * M.map (algebraMap ℤ F) = A * W) (hZ : W * Z.map (algebraMap ℤ F) = Z' * W)
    (hA : ∀ i, A i i = 0) (hZ' : ∀ i j, i ≠ j → Z' i j = 0)
    (a d : B → ℕ) (f : B → R) (s : R)
    (hs : ∀ (T U : powersetCard I k) (i j : I), i ∈ T.val → j ∉ T.val →
      U.val = insert j (T.val.erase i) → e U s = ∑ p, α i ^ a p * α j ^ d p * e T (f p))
    (x y : R) :
    additiveCompoundMap b (M + Z) (x + y * s) =
      additiveCompoundMap b (M + Z) x + additiveCompoundMap b Z y * s +
      ∑ p, additiveCompoundMap b (X ^ a p * M * X ^ d p) y * f p := by
  have hsum : W * (M + Z).map (algebraMap ℤ F) = (A + Z') * W := by
    rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul, hM, hZ]
  refine scaledAdditiveCompound_recover_ring δ A Z' hA hZ'
    (fun p i => α i ^ a p) (fun p i => α i ^ d p) e hinj
    (additiveCompoundMap b (M + Z)) (additiveCompoundMap b Z)
    (fun p => additiveCompoundMap b (X ^ a p * M * X ^ d p))
    f s hs (additiveCompoundMap_eval b e he hS hδ hsum) (additiveCompoundMap_eval b e he hS hδ hZ)
    ?_ x y
  intro p
  apply additiveCompoundMap_eval b e he hS hδ
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_pow, Matrix.map_pow]
  exact intertwine_pow_sandwich hX hM _ _

end RSFBase

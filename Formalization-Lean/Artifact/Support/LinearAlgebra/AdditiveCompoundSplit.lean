import Artifact.Support.LinearAlgebra.AdditiveCompoundAction
import Artifact.Support.LinearAlgebra.RootCoordinates

/-! # Recovery for a commutator and a polynomial in the coordinate operator -/

noncomputable section
namespace RSFBase
open Matrix Set Module

variable {m k : ℕ} {R F : Type*} [CommRing R] [Field F]

/-- Entrywise base change preserves polynomial combinations. -/
theorem powerCombination_map (X : Matrix (Fin m) (Fin m) R) (z : Fin m → R) (f : R →+* F) :
    (powerCombination X z).map f = powerCombination (X.map f) (fun a => f (z a)) := by
  rw [← RingHom.mapMatrix_apply, powerCombination, powerCombination, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RingHom.mapMatrix_apply, ← Matrix.map_pow]
  ext i j : 1
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, smul_eq_mul, map_mul]

set_option maxHeartbeats 600000 in
/-- Any integer matrix C and integer vector z are allowed. In particular,
the same identity holds separately for each rounded real and imaginary block. -/
theorem additiveCompoundMap_recover_split
    (b : Basis (powersetCard (Fin m) k) ℤ R) (e : powersetCard (Fin m) k → R →+* F)
    (hinj : Function.Injective fun z => fun U => e U z)
    {S : Matrix (powersetCard (Fin m) k) (powersetCard (Fin m) k) F}
    {δ : powersetCard (Fin m) k → F} {X : Matrix (Fin m) (Fin m) ℤ} {c : F}
    {α : Fin m → F} (hα : Function.Injective α) (he : ∀ U V, S U V = e U (b V))
    (hS : diagonal δ * S = compound k (c • vandermonde α)) (hδ : ∀ U, δ U ≠ 0)
    (hX : vandermonde α * X.map (algebraMap ℤ F) = diagonal α * vandermonde α)
    (f : Fin k × Fin (m - k) → R) (s : R)
    (hs : ∀ (T U : powersetCard (Fin m) k) (i j : Fin m), i ∈ T.val → j ∉ T.val →
      U.val = insert j (T.val.erase i) → e U s = ∑ p, α i ^ p.1.val * α j ^ p.2.val * e T (f p))
    (C : Matrix (Fin m) (Fin m) ℤ) (z : Fin m → ℤ) (x y : R) :
    let M := X * C - C * X
    let Z := powerCombination X z
    additiveCompoundMap b (M + Z) (x + y * s) =
      additiveCompoundMap b (M + Z) x + additiveCompoundMap b Z y * s +
      ∑ p : Fin k × Fin (m - k), additiveCompoundMap b (X ^ p.1.val * M * X ^ p.2.val) y * f p := by
  intro M Z
  let W := vandermonde α
  let f' := algebraMap ℤ F
  have hW : IsUnit W.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hα)
  have hY (Y : Matrix (Fin m) (Fin m) ℤ) :
      W * Y.map f' = (W * Y.map f' * W⁻¹) * W := (nonsing_inv_mul_cancel_right _ _ hW).symm
  have hM : ∀ i, (W * M.map f' * W⁻¹) i i = 0 := by
    rw [show M = X * C - C * X from rfl, ← RingHom.mapMatrix_apply, map_sub,
      map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    exact root_commutator_diag_zero hW hX _
  have hZ : (W * Z.map f' * W⁻¹).IsDiag := by
    rw [show Z = powerCombination X z from rfl, powerCombination_map]
    exact root_powerCombination_isDiag hα hX _
  exact additiveCompoundMap_recover (B := Fin k × Fin (m - k)) (M := M) (Z := Z)
    b e hinj he hS hδ hX (hY M) (hY Z) hM
    (fun _ _ hij => hZ hij) (fun p => p.1.val) (fun p => p.2.val) f s hs x y

end RSFBase

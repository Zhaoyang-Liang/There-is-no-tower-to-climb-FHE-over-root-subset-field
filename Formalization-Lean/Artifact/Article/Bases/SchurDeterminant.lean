import Artifact.Support.LinearAlgebra.CompoundDet
import Artifact.Article.Bases.SchurMatrix

/-! # Determinant of the Schur evaluation matrix -/

noncomputable section
open Set Matrix

namespace RSF
open RSFBase

variable {m k : ℕ} {R F : Type*} [CommRing R] [Field F]

private theorem vandermonde_det_pairs (v : Fin m → R) :
    (vandermonde v).det = ∏ i : Fin m, ∏ j : Fin m, if i < j then v j - v i else 1 := by
  rw [det_vandermonde]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]

/-- The row denominators have the same signs as the ambient Vandermonde
differences because each row set is enumerated increasingly. -/
theorem prod_det_vandermonde_selected (k : ℕ) (v : Fin m → R) :
    (∏ s : powersetCard (Fin m) k, (vandermonde (selectedValues v s)).det) =
      (vandermonde v).det ^ (if 2 ≤ k then (m - 2).choose (k - 2) else 0) := by
  let f := fun i j : Fin m => if i < j then v j - v i else 1
  have he (s : powersetCard (Fin m) k) :
      (vandermonde (selectedValues v s)).det = ∏ i ∈ s.val, ∏ j ∈ s.val, f i j := by
    let e := powersetCard.ofFinEmbEquiv.symm s
    have hs : Finset.univ.map e.toEmbedding = s.val :=
      congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply s)
    rw [vandermonde_det_pairs, ← hs, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (if i < j then v (e j) - v (e i) else 1) =
      if e i < e j then v (e j) - v (e i) else 1
    simp only [e.lt_iff_lt]
  simp_rw [he]
  rw [prod_powersetCard_prod_pairs k f (by simp [f]), Fintype.card_fin,
    vandermonde_det_pairs]

/-- Each pair of roots appears in the full determinant and in some of the
row factors. The difference of the two multiplicities is the order exponent. -/
theorem det_schurMatrix (hm : 2 ≤ m) (hk : 1 ≤ k) (h : k ≤ m) {v : Fin m → F}
    (hv : Function.Injective v) :
    (schurMatrix h v).det = (vandermonde v).det ^ (m - 2).choose (k - 1) := by
  have hp : (m - 1).choose (k - 1) =
      (if 2 ≤ k then (m - 2).choose (k - 2) else 0) + (m - 2).choose (k - 1) := by
    split_ifs with hk'
    · have hm' : m - 1 = (m - 2) + 1 := by omega
      have hk'' : k - 1 = (k - 2) + 1 := by omega
      rw [hm', hk'', Nat.choose_succ_succ]
    · have : k = 1 := by omega
      simp [this]
  have hd := congrArg Matrix.det (rowFactors_mul_schur h 1 hv)
  rw [one_smul, Matrix.det_mul, det_compound hk (by simpa using h),
    Fintype.card_fin, rowFactors, det_diagonal] at hd
  simp only [one_pow, one_mul] at hd
  rw [prod_det_vandermonde_selected, hp, pow_add] at hd
  exact mul_left_cancel₀ (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hv)) hd

/-- The squared determinant in the order discriminant identity. -/
theorem det_schurMatrix_sq (hm : 2 ≤ m) (hk : 1 ≤ k) (h : k ≤ m) {v : Fin m → F}
    (hv : Function.Injective v) :
    (schurMatrix h v).det ^ 2 =
      ((vandermonde v).det ^ 2) ^ (m - 2).choose (k - 1) := by
  rw [det_schurMatrix hm hk h hv, ← pow_mul, ← pow_mul, Nat.mul_comm _ 2]

end RSF

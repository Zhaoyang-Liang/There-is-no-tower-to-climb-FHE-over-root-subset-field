import Artifact.Support.RootSubsetFields.NeighborWeights

/-! # Assembling the diagonal and the two-root weight in NTWeights -/

noncomputable section
namespace RootSubsetFields
open RSFBase Matrix Set Polynomial

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] {m k : ℕ}
  (hm : Fintype.card I = m) (α : I → ℂ)
  (A : Matrix (powersetCard I k) (powersetCard I k) ℂ)
  (encode : (powersetCard I k → ℂ) → R) (g h : R[X])

/-- Encode the diagonal once and each of the k(m−k) coefficient slots once.
The weights at every directed edge are evaluations of one element of the
two-root algebra. -/
def packedNeighborWeights : R × TwoRoot.Quotient g h :=
  (encode (fun T => A T T),
    ∑ a : Fin k, ∑ b : Fin (m - k),
      algebraMap R (TwoRoot.Quotient g h)
        (encode fun T => neighborWeightCoeffs hm α A T a b) *
      TwoRoot.generator g h false ^ a.val * TwoRoot.generator g h true ^ b.val)

/-- Evaluation at a replacement pair uses the encoded, possibly rounded,
coefficients in the same bivariate polynomial as the interpolation step. -/
theorem packedNeighborWeights_eval (T : powersetCard I k) (p : NeighborPair T)
    (ev : R →+* ℂ) (grid : TwoRoot.Quotient g h →+* ℂ)
    (he : ∀ x : R, grid (algebraMap R (TwoRoot.Quotient g h) x) = ev x)
    (hu : grid (TwoRoot.generator g h false) = α p.1)
    (hv : grid (TwoRoot.generator g h true) = α p.2) :
    let W := packedNeighborWeights hm α A encode g h
    W.1 = encode (fun U => A U U) ∧
    grid W.2 = gridValue (Matrix.of fun a b =>
      ev (encode fun U => neighborWeightCoeffs hm α A U a b)) (α p.1) (α p.2) := by
  refine ⟨rfl, ?_⟩
  simp only [packedNeighborWeights, map_sum, map_mul, he, map_pow, hu, hv, gridValue, of_apply]

/-- The normalized discrepancy of each encoded edge is exactly the polynomial
with coefficient discrepancies. There is no assumption of exact encoding. -/
theorem packedNeighborWeights_sub (hα : Function.Injective α)
    (T : powersetCard I k) (p : NeighborPair T)
    (ev : R →+* ℂ) (grid : TwoRoot.Quotient g h →+* ℂ)
    (he : ∀ x : R, grid (algebraMap R (TwoRoot.Quotient g h) x) = ev x)
    (hu : grid (TwoRoot.generator g h false) = α p.1)
    (hv : grid (TwoRoot.generator g h true) = α p.2) (Δ : ℝ) :
    let W := packedNeighborWeights hm α A encode g h
    let C := neighborWeightCoeffs hm α A
    grid W.2 / Δ - A T (neighborSubset T p) =
      gridValue (Matrix.of fun a b => ev (encode fun U => C U a b) / Δ - C T a b)
        (α p.1) (α p.2) := by
  dsimp only
  rw [(packedNeighborWeights_eval hm α A encode g h T p ev grid he hu hv).2,
    ← neighborWeightCoeffs_eval hm α A hα T p]
  simp only [gridValue, of_apply, sub_mul,
    Finset.sum_sub_distrib, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The actual coordinates used by NeighborTrace are precisely the separately
encoded coefficient vectors, under the degree identifications of the two factors. -/
theorem packedNeighborWeights_coordinates (hg : g.Monic) (hh : h.Monic)
    (hdg : g.natDegree = k) (hdh : h.natDegree = m - k) :
    let B := (TwoRoot.basis hg hh).reindex (Equiv.prodCongr (finCongr hdg) (finCongr hdh))
    B.equivFun (packedNeighborWeights hm α A encode g h).2 =
      fun p => encode fun T => neighborWeightCoeffs hm α A T p.1 p.2 := by
  intro B
  apply B.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply, Fintype.sum_prod_type]
  dsimp only [packedNeighborWeights]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hb : B (a,b) =
      TwoRoot.generator g h false ^ a.val * TwoRoot.generator g h true ^ b.val := by
    unfold B
    rw [Module.Basis.reindex_apply]
    change TwoRoot.basis hg hh (Fin.cast hdg.symm a, Fin.cast hdh.symm b) = _
    rw [TwoRoot.basis_apply]
    simp [TwoRoot.generator, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hb, Algebra.smul_def, ← mul_assoc]

end RootSubsetFields

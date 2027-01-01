import Artifact.Article.Bases.SchurMatrix
import Artifact.Support.Combinatorics.ReplacementDistance
import Artifact.Support.LinearAlgebra.MonomialSymmetric
import Artifact.Support.LinearAlgebra.SchurPermutation

/-! # Conjugation of ordered root subsets and their Schur row factors -/

noncomputable section
namespace RSF
open RSFBase Matrix Set
open scoped ComplexConjugate

variable {m k : ℕ} {α : Fin m → ℂ}

/-- Conjugation reverses the order of a sorted subset. -/
theorem conj_selectedValues (hc : ∀ i, conj (α i) = α i.rev) (T : powersetCard (Fin m) k) :
    (starRingEnd ℂ) ∘ selectedValues α T =
      selectedValues α (subsetConjugation k Fin.revPerm T) ∘ Fin.revPerm := by
  let t := powersetCard.ofFinEmbEquiv.symm T
  let r : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono (fun i => (t i.rev).rev)
    (fun {_ _} hij => Fin.rev_lt_rev.mpr (t.strictMono (Fin.rev_lt_rev.mpr hij)))
  have ht : Finset.univ.map t.toEmbedding = T.val :=
    congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply T)
  have hr : powersetCard.ofFinEmbEquiv r = subsetConjugation k Fin.revPerm T := by
    apply Subtype.ext
    change Finset.univ.map ((Fin.revPerm.toEmbedding.trans t.toEmbedding).trans
      Fin.revPerm.toEmbedding) = T.val.map Fin.revPerm.toEmbedding
    rw [← Finset.map_map, ← Finset.map_map, Finset.map_univ_equiv, ht]
  rw [← hr, selectedValues, selectedValues, Equiv.symm_apply_apply]
  funext i
  change conj (α (t i)) = α (t i.rev.rev).rev
  rw [Fin.rev_rev, hc]

/-- The order reversal drops out of the symmetric Schur value. -/
theorem conj_schurMatrix (h : k ≤ m) (hc : ∀ i, conj (α i) = α i.rev)
    (T J : powersetCard (Fin m) k) :
    conj (schurMatrix h α T J) = schurMatrix h α (subsetConjugation k Fin.revPerm T) J := by
  simp only [schurMatrix, of_apply, map_schurValue, conj_selectedValues hc, schurValue_comp]

/-- The diagonal factor of the row indexed by T for a common real scaling r. -/
def schurDelta (k : ℕ) (r : ℝ) (α : Fin m → ℂ) (T : powersetCard (Fin m) k) : ℂ :=
  (r : ℂ) ^ k * (vandermonde (selectedValues α T)).det

theorem schurDelta_ne_zero (hα : Function.Injective α) {r : ℝ} (hr : r ≠ 0)
    (T : powersetCard (Fin m) k) : schurDelta k r α T ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr)) (selected_vandermonde_ne_zero hα T)

theorem schurDelta_diagonal (k : ℕ) (r : ℝ) (α : Fin m → ℂ) :
    diagonal (schurDelta k r α) = rowFactors k (r : ℂ) α := rfl

theorem schurDelta_minor (h : k ≤ m) (r : ℝ) (α : Fin m → ℂ) (T : powersetCard (Fin m) k) :
    schurDelta k r α T =
      (((r : ℂ) • vandermonde α).submatrix (powersetCard.ofFinEmbEquiv.symm T) (Fin.castLE h)).det := by
  rw [← rowFactors_entry, ← schurDelta_diagonal, diagonal_apply_eq]

/-- The alternating denominator retains the sign of the reversal permutation. -/
theorem conj_schurDelta (hc : ∀ i, conj (α i) = α i.rev) (r : ℝ)
    (T : powersetCard (Fin m) k) :
    conj (schurDelta k r α T) =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℂ) *
        schurDelta k r α (subsetConjugation k Fin.revPerm T) := by
  have he : (vandermonde (selectedValues α T)).map (starRingEnd ℂ) =
      (vandermonde (selectedValues α (subsetConjugation k Fin.revPerm T))).submatrix
        Fin.revPerm id := by
    ext i j
    rw [Matrix.map_apply, submatrix_apply, vandermonde_apply, vandermonde_apply, map_pow]
    exact congrArg (fun z => z ^ j.val) (congrFun (conj_selectedValues hc T) i)
  rw [schurDelta, schurDelta, map_mul, map_pow, Complex.conj_ofReal, RingHom.map_det,
    RingHom.mapMatrix_apply, he, det_permute, mul_left_comm]

/-- Reversing three positions swaps the first and last, hence the minus sign. -/
theorem schurDelta_triple_conj (hc : ∀ i, conj (α i) = α i.rev) (r : ℝ)
    (T : powersetCard (Fin m) 3) :
    schurDelta 3 r α (subsetConjugation 3 Fin.revPerm T) = -conj (schurDelta 3 r α T) := by
  have he : (Fin.revPerm : Equiv.Perm (Fin 3)) = Equiv.swap 0 2 :=
    Equiv.ext (by decide)
  rw [conj_schurDelta hc, he, Equiv.Perm.sign_swap (by decide)]
  simp

theorem isUnit_det_schurMatrix (h : k ≤ m) (hα : Function.Injective α) :
    IsUnit (schurMatrix h α).det := by
  have hu : IsUnit (vandermonde α).det :=
    isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hα)
  have he : compound k (vandermonde α)⁻¹ * rowFactors k 1 α * schurMatrix h α = 1 := by
    rw [Matrix.mul_assoc, rowFactors_mul_schur h 1 hα, one_smul, ← compound_mul,
      nonsing_inv_mul _ hu, compound, Matrix.toLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]
  have hd := congrArg Matrix.det he
  rw [det_mul, det_one] at hd
  exact isUnit_of_mul_isUnit_right (hd.symm ▸ isUnit_one)

end RSF

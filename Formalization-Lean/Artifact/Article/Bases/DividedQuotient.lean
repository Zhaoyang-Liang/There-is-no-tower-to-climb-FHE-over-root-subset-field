import Artifact.Support.Combinatorics.SubsetMultiplicity
import Artifact.Support.LinearAlgebra.DiagonalQuotient
import Artifact.Article.Orders.OrderIndex
import Mathlib.Algebra.Squarefree.Basic

/-! # Index and maximality from the divided integral basis -/

noncomputable section
open Module NumberField

namespace RSF
open RSFBase RootSubsetFields Set

variable {m k : ℕ}

/-- The divided columns contain exponent m-1 and omit exponent 0. -/
def dividedIndices (hm : 2 ≤ m) (k : ℕ) : Finset (powersetCard (Fin m) k) :=
  Finset.univ.filter fun s =>
    (⟨m - 1, by omega⟩ : Fin m) ∈ s.val ∧ (⟨0, by omega⟩ : Fin m) ∉ s.val

theorem card_dividedIndices (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (dividedIndices hm k).card = (m - 2).choose (k - 1) := by
  unfold dividedIndices
  rw [card_powersetCard_mem_notMem hk (by intro h; have := congrArg Fin.val h; simp at this; omega),
    Fintype.card_fin]

/-- The squarefree criterion for the positive discriminant factor. -/
theorem squarefree_trinomialDiscFactor_iff (hm : 2 ≤ m) (hev : Even m)
    {c : ℕ} {d : ℤ} (hd : Squarefree d)
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d) :
    Squarefree (trinomialDiscFactor m) ↔ c = 1 := by
  rw [← abs_intTrinomial_discr hm hev, ← Int.natCast_natAbs, Int.squarefree_natCast,
    Int.squarefree_natAbs, hD]
  constructor
  · intro hs
    have hunit := Int.isUnit_iff.mp (hs (c : ℤ) ⟨d, by rw [pow_two]⟩)
    omega
  · rintro rfl
    simpa using hd

/-- Conditional on the diagonal inclusion of the two displayed integral
bases, all index, quotient, maximality and field discriminant claims follow. -/
theorem quotient_of_divided_basis (hm : 2 ≤ m) (hev : Even m)
    (T : Finset (Roots (trinomial m))) (hk : 1 ≤ T.card) (hkm : T.card < m)
    {c : ℕ} {d : ℤ} (hc : 0 < c) (hd : Squarefree d)
    (hD : (intTrinomial m).discr = (c : ℤ) ^ 2 * d) :
    let K := rootField (trinomial m) T
    let _ : NumberField K := NumberField.mk
    let A := coefficientRing (root (trinomial m)) T
    let n := (m - 2).choose (T.card - 1)
    ∀ (i : A →ₐ[ℤ] 𝓞 K), (∀ x : A, (i x : K) = x.val) →
    ∀ (b : Basis (powersetCard (Fin m) T.card) ℤ A)
      (B : Basis (powersetCard (Fin m) T.card) ℤ (𝓞 K)),
      (∀ J, i (b J) = (if J ∈ dividedIndices hm T.card then (c : ℤ) else 1) • B J) →
      Nonempty (((𝓞 K) ⧸ i.toLinearMap.range) ≃+ (Fin n → ZMod c)) ∧
      Nat.card ((𝓞 K) ⧸ i.toLinearMap.range) = c ^ n ∧
      (A = integralClosure ℤ K ↔ Squarefree (trinomialDiscFactor m)) ∧
      NumberField.discr K = d ^ n := by
  intro K inst A n i hi b B hb
  let _ : IsFractionRing A K := coefficientRing_fraction _ _
  have hs : (dividedIndices hm T.card).card = n := card_dividedIndices hm hk
  let e := quotientEquivOfDiagonal i.toLinearMap b B (dividedIndices hm T.card) c hb
  let e' := LinearEquiv.funCongrLeft ℤ (ZMod c) (Finset.equivFinOfCardEq hs).symm
  have hidx := card_quotient_of_diagonal i.toLinearMap b B _ _ hb
  rw [hs] at hidx
  refine ⟨⟨(e.trans e').toAddEquiv⟩, hidx, ?_, ?_⟩
  · have hn : 0 < n := Nat.choose_pos (by omega)
    refine (order_eq_integralClosure_iff_card_eq_one (K := K) A i hi).trans ?_
    rw [hidx, Nat.pow_eq_one,
      or_iff_left hn.ne', squarefree_trinomialDiscFactor_iff hm hev hd hD]
  · refine (order_index_eq_iff_discr_eq A b i hi (pow_pos hc n) ?_).mp hidx
    rw [coefficientRing_discr hm hev T hk b, hD, mul_pow, Nat.cast_pow,
      pow_right_comm (c : ℤ) n 2]

end RSF

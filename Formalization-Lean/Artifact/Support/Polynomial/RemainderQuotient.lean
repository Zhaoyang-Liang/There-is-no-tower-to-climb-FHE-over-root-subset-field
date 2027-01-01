import Artifact.Support.Polynomial.RemainderDivisibility
import Artifact.Support.Combinatorics.SubsetMultiplicity
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.ZMod.Basic

/-! # Index bounds from an integral basis of remainder minors -/

namespace RSFBase

open Module Set Polynomial

variable {R : Type*} [CommRing R] {m k c n : ℕ}

/-- If an ideal contains c and every basis vector outside s, the quotient
is a linear image of |s| copies of ℤ/cℤ. No independence modulo c is needed. -/
theorem quotient_surjective_of_basis_subset {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ R) (I : Ideal R) (hc : (c : R) ∈ I) (s : Finset ι)
    (hs : ∀ i, i ∉ s → b i ∈ I) (hn : s.card = n) :
    ∃ f : (Fin n → ZMod c) →ₗ[ℤ] (R ⧸ I), Function.Surjective f := by
  let π := Ideal.Quotient.mk I
  have hc' : (c : R ⧸ I) = 0 := by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
  let ρ := ZMod.castHom (ringChar.dvd hc') (R ⧸ I)
  let L : (s → ZMod c) →+ (R ⧸ I) :=
    { toFun := fun z => ∑ i : s, ρ (z i) * π (b i.val)
      map_zero' := by simp
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib] }
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨fun i => (b.repr x i.val : ZMod c), ?_⟩
    change (∑ i : s, ρ (b.repr x i.val : ZMod c) * π (b i.val)) = π x
    simp only [map_intCast, ← zsmul_eq_mul, ← map_zsmul]
    rw [Finset.sum_coe_sort s (fun i => π (b.repr x i • b i)),
      Finset.sum_subset (Finset.subset_univ s) ?_, ← map_sum, b.sum_repr]
    intro i _ hi
    rw [map_zsmul, show π (b i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hs i hi),
      smul_zero]
  let e := LinearEquiv.funCongrLeft ℤ (ZMod c) (Finset.equivFinOfCardEq hn)
  exact ⟨L.toIntLinearMap.comp e.toLinearMap, hL.comp e.surjective⟩

/-- A finite cardinality bound obtained without assuming the quotient finite. -/
theorem card_le_of_zmod_surjection {M : Type*} [AddCommGroup M] (hc : 0 < c)
    {f : (Fin n → ZMod c) →ₗ[ℤ] M} (hf : Function.Surjective f) :
    Finite M ∧ Nat.card M ≤ c ^ n := by
  let _ : NeZero c := ⟨hc.ne'⟩
  refine ⟨Finite.of_surjective f hf, ?_⟩
  simpa only [Nat.card_fun, Nat.card_zmod, Nat.card_fin] using Nat.card_le_card_of_surjective f hf



/-- A determinant belongs to an ideal containing all entries in one column. -/
theorem det_mem_ideal_of_column {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Ideal R} (A : Matrix ι ι R) (j : ι) (h : ∀ i, A i j ∈ I) : A.det ∈ I := by
  rw [Matrix.det_apply']
  refine Submodule.sum_mem _ fun σ _ => Ideal.mul_mem_left _ _ ?_
  exact I.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) (h (σ j))

/-- Only minors containing the constant column and omitting the final column
can have nonzero image in an ideal quotient killing both constant terms. -/
theorem remainderMinor_mem_of_not_surviving (hm : 2 ≤ m) (hk : 1 ≤ k)
    (F G H : R[X]) (hF : G * H = F) (hG : G.Monic)
    {I : Ideal R} (hg : G.coeff 0 ∈ I) (hh : H.coeff 0 ∈ I)
    (J : powersetCard (Fin m) k)
    (hJ : ¬ ((⟨0, by omega⟩ : Fin m) ∈ J.val ∧ (⟨m - 1, by omega⟩ : Fin m) ∉ J.val)) :
    remainderMinor F G J ∈ I := by
  let e := powersetCard.ofFinEmbEquiv.symm J
  let A := (remainderMatrix k m F G).submatrix id e
  let last : Fin m := ⟨m - 1, by omega⟩
  by_cases hlast : last ∈ J.val
  · obtain ⟨j, hj⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J last).mpr hlast
    have he : (e j).val + 1 = m := by rw [show e j = last from hj]; unfold last; simp; omega
    apply det_mem_ideal_of_column A j
    intro i
    change (remainderPolynomial F (e j) %ₘ G).coeff i.val ∈ I
    rw [remainderPolynomial, ite_eq_left he, ← hF, divX_product_modByMonic _ _ hG, coeff_C_mul]
    exact I.mem_of_dvd (dvd_mul_right _ _) hh
  · have hzero : (⟨0, by omega⟩ : Fin m) ∉ J.val := fun hz => hJ ⟨hz, hlast⟩
    change A.det ∈ I
    rw [← Matrix.det_transpose]
    apply det_mem_ideal_of_column _ (⟨0, hk⟩ : Fin k)
    intro i
    have hi : e i ∈ J.val :=
      (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨i, rfl⟩
    have hne : (e i).val ≠ 0 := fun h => hzero ((show e i = ⟨0, by omega⟩ from Fin.ext h) ▸ hi)
    have hne' : (e i).val + 1 ≠ m := by
      intro h
      exact hlast ((show e i = last from Fin.ext (by change (e i).val = m - 1; omega)) ▸ hi)
    change (remainderPolynomial F (e i) %ₘ G).coeff 0 ∈ I
    rw [remainderPolynomial, ite_eq_right hne']
    exact I.mem_of_dvd (coeff_zero_dvd_pow_remainder G hne) hg

/-- The surviving minors generate the additive quotient, as an explicit
linear image of one copy of ℤ/cℤ for each such minor. -/
theorem remainderMinor_quotient_surjective (hm : 2 ≤ m) (hk : 1 ≤ k)
    (F G H : R[X]) (hF : G * H = F) (hG : G.Monic)
    (b : Basis (powersetCard (Fin m) k) ℤ R) (hb : ∀ J, b J = remainderMinor F G J)
    (I : Ideal R) (hc : (c : R) ∈ I) (hg : G.coeff 0 ∈ I) (hh : H.coeff 0 ∈ I) :
    ∃ f : (Fin ((m - 2).choose (k - 1)) → ZMod c) →ₗ[ℤ] (R ⧸ I), Function.Surjective f := by
  let z : Fin m := ⟨0, by omega⟩
  let l : Fin m := ⟨m - 1, by omega⟩
  let s := Finset.univ.filter (fun J : powersetCard (Fin m) k => z ∈ J.val ∧ l ∉ J.val)
  apply quotient_surjective_of_basis_subset b I hc s
  · intro J hJ
    rw [hb]
    apply remainderMinor_mem_of_not_surviving hm hk F G H hF hG hg hh
    exact fun hp => hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  · have hne : z ≠ l := by intro he; have := congrArg Fin.val he; simp [z, l] at this; omega
    unfold s
    rw [card_powersetCard_mem_notMem hk hne, Fintype.card_fin]

/-- The conductor candidate (c,G₀,H₀) has index at most c^binom(m-2,k-1). -/
theorem remainderMinor_card_quotient_le (hm : 2 ≤ m) (hk : 1 ≤ k) (hc : 0 < c)
    (F G H : R[X]) (hF : G * H = F) (hG : G.Monic)
    (b : Basis (powersetCard (Fin m) k) ℤ R) (hb : ∀ J, b J = remainderMinor F G J) :
    let I := Ideal.span {(c : R), G.coeff 0, H.coeff 0}
    Finite (R ⧸ I) ∧ Nat.card (R ⧸ I) ≤ c ^ ((m - 2).choose (k - 1)) := by
  intro I
  have hc' : (c : R) ∈ I := Ideal.subset_span (mem_insert _ _)
  have hg : G.coeff 0 ∈ I := Ideal.subset_span (mem_insert_of_mem _ (mem_insert _ _))
  have hh : H.coeff 0 ∈ I :=
    Ideal.subset_span (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
  obtain ⟨f, hf⟩ := remainderMinor_quotient_surjective hm hk F G H hF hG b hb I hc' hg hh
  exact card_le_of_zmod_surjection hc hf


/-- For finite-index ideals, an inclusion and the reverse index inequality
force equality by injectivity of the canonical quotient map. -/
theorem ideal_eq_of_le_of_card_quotient_le {I J : Ideal R} [Finite (R ⧸ I)]
    (hIJ : I ≤ J) (hcard : Nat.card (R ⧸ I) ≤ Nat.card (R ⧸ J)) : I = J := by
  have hinj := ((Ideal.Quotient.factor_surjective hIJ).bijective_of_nat_card_le hcard).injective
  apply le_antisymm hIJ
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  rw [Ideal.Quotient.factor_mk, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

/-- Any ideal containing the conductor candidate with index at least the
expected value is exactly the conductor candidate. -/
theorem remainderMinor_span_eq_of_le (hm : 2 ≤ m) (hk : 1 ≤ k) (hc : 0 < c)
    (F G H : R[X]) (hF : G * H = F) (hG : G.Monic)
    (b : Basis (powersetCard (Fin m) k) ℤ R) (hb : ∀ J, b J = remainderMinor F G J)
    {J : Ideal R} (hle : Ideal.span {(c : R), G.coeff 0, H.coeff 0} ≤ J)
    (hcard : c ^ ((m - 2).choose (k - 1)) ≤ Nat.card (R ⧸ J)) :
    J = Ideal.span {(c : R), G.coeff 0, H.coeff 0} := by
  obtain ⟨hfin, hup⟩ := remainderMinor_card_quotient_le hm hk hc F G H hF hG b hb
  exact (ideal_eq_of_le_of_card_quotient_le hle (hup.trans hcard)).symm

end RSFBase

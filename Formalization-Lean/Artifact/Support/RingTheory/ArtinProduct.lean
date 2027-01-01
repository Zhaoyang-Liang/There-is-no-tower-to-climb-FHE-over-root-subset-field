import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Adjoin.Basic

/-! # Artinian product decomposition and its residue maps -/

noncomputable section
namespace RSFBase
open IsLocalRing

section Decomposition
variable (B : Type*) [CommRing B] [IsArtinianRing B]

/-- A common positive exponent killing the nilradical. -/
def artinExponent : ℕ :=
  (Classical.choose (IsArtinianRing.isNilpotent_nilradical (R := B))).succ

instance artinExponent_neZero : NeZero (artinExponent B) :=
  ⟨Nat.succ_ne_zero _⟩

theorem nilradical_pow_artinExponent : nilradical B ^ artinExponent B = ⊥ := by
  rw [artinExponent, pow_succ, Classical.choose_spec
    (IsArtinianRing.isNilpotent_nilradical (R := B)), zero_mul, Ideal.zero_eq_bot]

/-- The Artinian ring itself, decomposed by the Chinese remainder theorem.
The maps are the canonical projections to the quotients by maximal ideal powers. -/
def artinProductEquiv :
    B ≃ₐ[B] (∀ i : MaximalSpectrum B, B ⧸ i.asIdeal ^ artinExponent B) :=
  (AlgEquiv.quotientBot B B).symm.trans
    ((Ideal.quotientEquivAlgOfEq B (nilradical_pow_artinExponent B).symm).trans
      (IsArtinianRing.quotNilradicalPowEquivPi B (artinExponent B)))

@[simp]
theorem artinProductEquiv_apply (x : B) (i : MaximalSpectrum B) :
    artinProductEquiv B x i = Ideal.Quotient.mk (i.asIdeal ^ artinExponent B) x := rfl

/-- In particular this applies to every finite commutative ring. -/
theorem exists_artin_product :
    ∃ n : ℕ, 0 < n ∧
      ∃ e : B ≃ₐ[ℤ] (∀ i : MaximalSpectrum B, B ⧸ i.asIdeal ^ n),
        ∀ x i, e x i = Ideal.Quotient.mk (i.asIdeal ^ n) x :=
  ⟨artinExponent B, Nat.succ_pos _, (artinProductEquiv B).toRingEquiv.toIntAlgEquiv,
    fun _ _ => rfl⟩

end Decomposition

section Factors
variable {B : Type*} [CommRing B] (i : MaximalSpectrum B) (n : ℕ)

scoped instance artinFactor_finite [Finite B] : Finite (B ⧸ i.asIdeal ^ n) :=
  Finite.of_surjective _ Ideal.Quotient.mk_surjective

scoped instance maximalQuotient_finite [Finite B] : Finite (B ⧸ i.asIdeal) :=
  Finite.of_surjective _ Ideal.Quotient.mk_surjective

variable [NeZero n]

/-- In a positive power quotient, the image of the maximal ideal is maximal. -/
theorem artinFactor_map_isMaximal :
    (i.asIdeal.map (Ideal.Quotient.mk (i.asIdeal ^ n))).IsMaximal := by
  apply Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  exact Ideal.pow_le_self (NeZero.ne n)

/-- Every maximal ideal of the quotient contains the image of the original
maximal ideal, since the image is nilpotent. -/
scoped instance artinFactor_isLocalRing : IsLocalRing (B ⧸ i.asIdeal ^ n) := by
  let π := Ideal.Quotient.mk (i.asIdeal ^ n)
  have h := artinFactor_map_isMaximal i n
  refine IsLocalRing.of_unique_max_ideal ⟨_, h, fun J hJ => ?_⟩
  apply Eq.symm
  apply h.eq_of_le hJ.ne_top
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.IsPrime.le_of_pow_le (n := n)
  exact (Ideal.mk_ker (I := i.asIdeal ^ n)).symm.trans_le (Ideal.ker_le_comap π)

theorem artinFactor_maximalIdeal :
    maximalIdeal (B ⧸ i.asIdeal ^ n) = i.asIdeal.map (Ideal.Quotient.mk (i.asIdeal ^ n)) :=
  (IsLocalRing.eq_maximalIdeal (artinFactor_map_isMaximal i n)).symm

/-- The residue field of the local factor is the original maximal quotient. -/
def artinFactorResidueEquiv :
    ResidueField (B ⧸ i.asIdeal ^ n) ≃+* B ⧸ i.asIdeal :=
  (Ideal.quotEquivOfEq (artinFactor_maximalIdeal i n)).trans
    (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.pow_le_self (NeZero.ne n)))

@[simp]
theorem artinFactorResidueEquiv_mk (x : B) :
    artinFactorResidueEquiv i n (residue _ (Ideal.Quotient.mk (i.asIdeal ^ n) x)) =
      Ideal.Quotient.mk i.asIdeal x := rfl

/-- The local factors have the same prime characteristic as the ambient ring. -/
scoped instance artinFactor_charP {p : ℕ} [Fact p.Prime] [CharP B p] :
    CharP (B ⧸ i.asIdeal ^ n) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (Ideal.Quotient.mk (i.asIdeal ^ n)), CharP.cast_eq_zero B p, map_zero]

scoped instance maximalQuotient_charP {p : ℕ} [Fact p.Prime] [CharP B p] :
    CharP (B ⧸ i.asIdeal) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (Ideal.Quotient.mk i.asIdeal), CharP.cast_eq_zero B p, map_zero]

scoped instance artinFactorResidue_finite [Finite B] :
    Finite (ResidueField (B ⧸ i.asIdeal ^ n)) :=
  Finite.of_equiv _ (artinFactorResidueEquiv i n).symm.toEquiv

scoped instance artinFactorResidue_charP {p : ℕ} [Fact p.Prime] [CharP B p] :
    CharP (ResidueField (B ⧸ i.asIdeal ^ n)) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (residue (B ⧸ i.asIdeal ^ n)),
    CharP.cast_eq_zero (B ⧸ i.asIdeal ^ n) p, map_zero]

end Factors

/-- A surjective map transports a tuple of integer-algebra generators. -/
theorem adjoin_int_range_eq_top_of_surjective {B C ι : Type*} [CommRing B] [CommRing C]
    (f : B →ₐ[ℤ] C) (hf : Function.Surjective f) {u : ι → B}
    (hu : Algebra.adjoin ℤ (Set.range u) = ⊤) :
    Algebra.adjoin ℤ (Set.range (f ∘ u)) = ⊤ := by
  rw [Set.range_comp, ← AlgHom.map_adjoin, hu, Algebra.map_top]
  exact (AlgHom.range_eq_top f).mpr hf

/-- A tuple generates precisely when its coordinate tuple generates the full
product of the local factors. Generating each projection alone does not suffice. -/
theorem artinProduct_adjoin_eq_top_iff {B ι : Type*} [CommRing B] [IsArtinianRing B] (u : ι → B) :
    Algebra.adjoin ℤ (Set.range (artinProductEquiv B ∘ u)) = ⊤ ↔
      Algebra.adjoin ℤ (Set.range u) = ⊤ := by
  let e := (artinProductEquiv B).toRingEquiv.toIntAlgEquiv
  constructor
  · intro h
    have h' := adjoin_int_range_eq_top_of_surjective e.symm.toAlgHom e.symm.surjective h
    have he : e.symm.toAlgHom ∘ (artinProductEquiv B ∘ u) = u :=
      funext fun j => e.symm_apply_apply (u j)
    rwa [he] at h'
  · exact adjoin_int_range_eq_top_of_surjective e.toAlgHom e.surjective

end RSFBase

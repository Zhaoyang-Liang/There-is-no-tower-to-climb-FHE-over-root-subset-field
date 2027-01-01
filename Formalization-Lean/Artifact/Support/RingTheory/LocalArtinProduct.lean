import Artifact.Support.RingTheory.LocalArtin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Generators of finite products of short local rings -/

namespace RSFBase
open IsLocalRing MvPolynomial

variable {ι : Type*}

/-- Integer polynomials in a tuple evaluate onto the ring precisely when
the tuple generates it as a unital integer algebra. -/
theorem aeval_int_surjective_iff {B : Type*} [CommRing B] (u : ι → B) :
    Function.Surjective (aeval (R := ℤ) u) ↔ Algebra.adjoin ℤ (Set.range u) = ⊤ := by
  rw [← AlgHom.range_eq_top, aeval_range]

/-- Generating tuples have the same integer polynomial relations exactly
when some ring isomorphism identifies the entries in order. -/
theorem ker_aeval_eq_iff_exists_ringEquiv {B C : Type*} [CommRing B] [CommRing C]
    {u : ι → B} {v : ι → C} (hu : Algebra.adjoin ℤ (Set.range u) = ⊤)
    (hv : Algebra.adjoin ℤ (Set.range v) = ⊤) :
    RingHom.ker (aeval (R := ℤ) u) = RingHom.ker (aeval (R := ℤ) v) ↔
      ∃ e : B ≃+* C, ∀ j, e (u j) = v j := by
  let f := (aeval (R := ℤ) u).toRingHom
  let g := (aeval (R := ℤ) v).toRingHom
  have hf : Function.Surjective f := (aeval_int_surjective_iff u).mpr hu
  have hg : Function.Surjective g := (aeval_int_surjective_iff v).mpr hv
  constructor
  · intro he
    change RingHom.ker f = RingHom.ker g at he
    let e := (RingHom.quotientKerEquivOfSurjective hf).symm.trans
      ((Ideal.quotEquivOfEq he).trans (RingHom.quotientKerEquivOfSurjective hg))
    have h (p) : e (f p) = g p := by
      simp only [e, RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply,
        Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    refine ⟨e, fun j => ?_⟩
    have h' : e (aeval u (X j : MvPolynomial ι ℤ)) = aeval v (X j : MvPolynomial ι ℤ) :=
      h (X j)
    rwa [aeval_X, aeval_X] at h'
  · rintro ⟨e, he⟩
    let φ := e.toRingHom.toIntAlgHom
    have he' : (fun j => φ (u j)) = v := funext he
    ext p
    have hφ (x : B) : x = 0 ↔ φ x = 0 := by
      rw [← map_zero φ]
      exact (show Function.Injective φ from e.injective).eq_iff.symm
    rw [RingHom.mem_ker, RingHom.mem_ker, hφ,
      comp_aeval_apply, he']

/-- Squaring the residue evaluation kernel gives polynomial relations for
any lifts when the maximal ideal has square zero. -/
theorem sq_ker_aeval_residue_le {B : Type*} [CommRing B] [IsLocalRing B]
    (hsq : maximalIdeal B ^ 2 = ⊥) {u : ι → ResidueField B} {v : ι → B}
    (hv : ∀ j, residue B (v j) = u j) :
    RingHom.ker (aeval (R := ℤ) u) ^ 2 ≤ RingHom.ker (aeval (R := ℤ) v) := by
  let φ := (residue B).toIntAlgHom
  have he : (fun j => φ (v j)) = u := funext hv
  have hmem (p : MvPolynomial ι ℤ) (hp : p ∈ RingHom.ker (aeval u)) :
      aeval v p ∈ maximalIdeal B := by
    rw [← residue_eq_zero_iff]
    change φ (aeval v p) = 0
    rw [comp_aeval_apply, he]
    exact RingHom.mem_ker.mp hp
  rw [pow_two, Ideal.mul_le]
  intro p hp q hq
  rw [RingHom.mem_ker, map_mul, ← Ideal.mem_bot, ← hsq, pow_two]
  exact Ideal.mul_mem_mul (hmem _ hp) (hmem _ hq)

variable {I : Type*} [Finite I] {B : I → Type*} [∀ i, CommRing (B i)]
  [∀ i, IsLocalRing (B i)]

/-- Given locally generating lifts whose residue tuples have distinct evaluation
kernels, the Chinese remainder theorem makes the tuples generate simultaneously. -/
theorem adjoin_pi_eq_top_of_residue {u : ∀ i, ι → ResidueField (B i)} {v : ∀ i, ι → B i}
    (hsq : ∀ i, maximalIdeal (B i) ^ 2 = ⊥)
    (hv : ∀ i j, residue (B i) (v i j) = u i j)
    (hgen : ∀ i, Algebra.adjoin ℤ (Set.range (v i)) = ⊤)
    (hsep : Function.Injective (fun i => RingHom.ker (aeval (R := ℤ) (u i)))) :
    Algebra.adjoin ℤ (Set.range (fun j i => v i j)) = ⊤ := by
  let K (i : I) := RingHom.ker (aeval (R := ℤ) (u i))
  have heval (i) := (aeval_int_surjective_iff (v i)).mpr (hgen i)
  have hmax (i) : (K i).IsMaximal := by
    refine RingHom.ker_isMaximal_of_surjective _ ?_
    intro x
    obtain ⟨b, rfl⟩ := (residue_surjective (R := B i)) x
    obtain ⟨p, rfl⟩ := heval i b
    let φ := (residue (B i)).toIntAlgHom
    have eq : (fun j => φ (v i j)) = u i := funext (hv i)
    refine ⟨p, ?_⟩
    change aeval (u i) p = φ (aeval (v i) p)
    rw [comp_aeval_apply, eq]
    rfl
  have hcop : Pairwise (fun i j => IsCoprime (K i ^ 2) (K j ^ 2)) := by
    intro i j hij
    have hi := hmax i
    have hj := hmax j
    exact (Ideal.isCoprime_of_isMaximal (show K i ≠ K j from hsep.ne hij)).pow
  apply (aeval_int_surjective_iff (fun j i => v i j)).mp
  intro y
  choose p hp using fun i => heval i (y i)
  obtain ⟨q, hq⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun i => K i ^ 2) hcop p
  refine ⟨q, funext fun i => ?_⟩
  have eq := RingHom.mem_ker.mp (sq_ker_aeval_residue_le (hsq i) (hv i) (hq i))
  rw [map_sub, hp, sub_eq_zero] at eq
  change Pi.evalAlgHom ℤ B i (aeval (fun j i => v i j) q) = y i
  rw [comp_aeval_apply]
  exact eq

/-- A generating tuple in each residue field, with no two tuples related by a
field isomorphism, lifts to a generating tuple of the full product. -/
theorem exists_generating_lifts_pi (B : I → Type*) [∀ i, CommRing (B i)]
    [∀ i, IsLocalRing (B i)] [∀ i, Finite (B i)] {k : ℕ} (hk : 0 < k)
    (hcard : ∀ i, Nat.card (B i) ≤ Nat.card (ResidueField (B i)) ^ 2)
    (u : ∀ i, Fin k → ResidueField (B i))
    (hu : ∀ i, Algebra.adjoin ℤ (Set.range (u i)) = ⊤)
    (hsep : ∀ i j, i ≠ j → ∀ e : ResidueField (B i) ≃+* ResidueField (B j),
      ¬ ∀ a, e (u i a) = u j a) :
    ∃ v : Fin k → ∀ i, B i, (∀ i a, residue (B i) (v a i) = u i a) ∧
      Algebra.adjoin ℤ (Set.range v) = ⊤ := by
  choose v hv hgen using fun i => exists_generating_lifts hk (hcard i) (u i) (hu i)
  refine ⟨fun a i => v i a, hv, adjoin_pi_eq_top_of_residue
    (fun i => maximalIdeal_sq_eq_bot_of_card (hcard i)) hv hgen ?_⟩
  intro i j he
  by_contra hij
  obtain ⟨e, h⟩ := (ker_aeval_eq_iff_exists_ringEquiv (hu i) (hu j)).mp he
  exact hsep i j hij e h

end RSFBase

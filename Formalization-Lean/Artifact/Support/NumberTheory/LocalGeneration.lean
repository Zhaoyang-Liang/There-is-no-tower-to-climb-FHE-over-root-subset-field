import Artifact.Support.NumberTheory.PrimitiveOrder
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.OrderOfElement

/-! # Lifting local algebra generators of a number field order -/

namespace RSFBase

section Ring

variable {R : Type*} [CommRing R]

private theorem nsmul_mem_of_quotient_card (B : Subalgebra ℤ R) (z : R) :
    Nat.card (R ⧸ B.toSubmodule) • z ∈ B := by
  apply (Submodule.Quotient.mk_eq_zero B.toSubmodule).mp
  rw [Submodule.Quotient.mk_smul]
  exact card_nsmul_eq_zero'

/-- A subalgebra containing mR is all of R if its image is all of R/pR
for every prime divisor p of the positive integer m. -/
theorem subalgebra_eq_top_of_surjective_mod_primes (B : Subalgebra ℤ R)
    {m : ℕ} (hm : 0 < m) (hB : ∀ z : R, m • z ∈ B)
    (hmod : ∀ p : ℕ, p.Prime → p ∣ m →
      B.map (Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : R)})) = ⊤) : B = ⊤ := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m = 1
    · subst m
      exact top_unique (fun z _ => by simpa using hB z)
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h
    apply ih (m / p) (Nat.div_lt_self hm hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos)
    · intro z
      let π := Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : R)})
      have hz : π z ∈ B.map π := by rw [hmod p hp hpm]; trivial
      obtain ⟨b, hb, he⟩ := Subalgebra.mem_map.mp hz
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he.symm)
      rw [← sub_add_cancel z b, hw, ← nsmul_eq_mul, smul_add, ← mul_smul,
        Nat.div_mul_cancel hpm]
      exact B.add_mem (hB w) (B.nsmul_mem hb _)
    · exact fun q hq hqm => hmod q hq (hqm.trans (Nat.div_dvd_of_dvd hpm))

/-- A single generator of finite additive index generates after reduction
at each prime not dividing that index. -/
theorem adjoin_mod_of_coprime_index (x : R) {p : ℕ}
    (hp : p.Coprime (Nat.card (R ⧸ (Algebra.adjoin ℤ ({x} : Set R)).toSubmodule))) :
    Algebra.adjoin ℤ ({Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : R)}) x} :
      Set (R ⧸ Ideal.span {(p : R)})) = ⊤ := by
  let B := Algebra.adjoin ℤ ({x} : Set R)
  let n := Nat.card (R ⧸ B.toSubmodule)
  let π := Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : R)})
  obtain ⟨a, b, he⟩ : IsCoprime (p : ℤ) (n : ℤ) := hp.isCoprime
  have hp0 : π (p : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hbn : π (b : R) * π (n : R) = 1 := by
    have h := congrArg (fun z : ℤ => π (z : R)) he
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, map_add,
      map_mul, map_one, hp0, mul_zero, zero_add] using h
  rw [← AlgHom.map_adjoin_singleton]
  apply top_unique
  intro z _
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℤ _ z
  refine Subalgebra.mem_map.mpr ⟨(b : R) * (n • w),
    B.mul_mem (B.intCast_mem b) (nsmul_mem_of_quotient_card B w), ?_⟩
  change π _ = π w
  rw [nsmul_eq_mul, map_mul, map_mul, ← mul_assoc, hbn, one_mul]

private theorem lift_mod_prime_divisors (n : ℕ)
    (u : ∀ p : ℕ, p.Prime → R ⧸ Ideal.span {(p : R)}) :
    ∃ a : R, ∀ p : ℕ, ∀ hp : p.Prime, p ∣ n → n ≠ 0 →
      Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : R)}) a = u p hp := by
  let I : ↥n.primeFactors → Ideal R := fun p => Ideal.span {(p.val : R)}
  have hI : Pairwise (fun p q => IsCoprime (I p) (I q)) := by
    intro p q hpq
    have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
      (Nat.prime_of_mem_primeFactors q.property)).mpr (fun h => hpq (Subtype.ext h))
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    simpa only [Int.cast_natCast] using hc.isCoprime.intCast (R := R)
  obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective (I := I) hI
    (fun p => u p.val (Nat.prime_of_mem_primeFactors p.property))
  exact ⟨a, fun p hp hpn hn => ha ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩⟩⟩

end Ring

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Every congruence class modulo a positive integer contains a primitive
element. Two members of the progression must generate the same intermediate
field, which then contains their difference and hence the original generator. -/
theorem exists_primitive_in_progression (A : Subalgebra ℤ K) (x : A)
    (hx : IntermediateField.adjoin ℚ ({x.val} : Set K) = ⊤) (a : A)
    {n : ℕ} (hn : 0 < n) :
    ∃ b : A, IntermediateField.adjoin ℚ ({(a + (n : A) * b).val} : Set K) = ⊤ := by
  let _ : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K ⟨x.val, hx⟩
  let f : ℕ → K := fun t => (a + (n : A) * ((t : A) * x)).val
  let E := fun t => IntermediateField.adjoin ℚ ({f t} : Set K)
  obtain ⟨u, v, huv, hE⟩ := Finite.exists_ne_map_eq_of_infinite E
  have hu : f u ∈ E u := IntermediateField.mem_adjoin_simple_self ℚ _
  have hv : f v ∈ E u := hE.symm ▸ IntermediateField.mem_adjoin_simple_self ℚ _
  have hsub : f u - f v = (n : K) * ((u : K) - v) * x.val := by
    change A.val (a + (n : A) * ((u : A) * x)) - A.val (a + (n : A) * ((v : A) * x)) =
      (n : K) * ((u : K) - v) * A.val x
    simp only [map_add, map_mul, map_natCast,
      add_sub_add_left_eq_sub, ← mul_sub, ← sub_mul, mul_assoc]
  have hne : (n : K) * ((u : K) - v) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (sub_ne_zero.mpr (Nat.cast_injective.ne huv))
  have hmem := (E u).div_mem ((E u).sub_mem hu hv)
    ((E u).mul_mem ((E u).natCast_mem n) ((E u).sub_mem ((E u).natCast_mem u)
      ((E u).natCast_mem v)))
  rw [hsub, mul_div_cancel_left₀ _ hne] at hmem
  refine ⟨(u : A) * x, top_unique ?_⟩
  rw [← hx]
  exact IntermediateField.adjoin_simple_le_iff.mpr hmem

/-- Local-to-global generation of an order. The first CRT lift is perturbed
to remain primitive. A second CRT lift only has to prescribe the remaining
coordinates at primes dividing the new index. At primes not dividing the
original index, the original primitive element supplies a second generator. -/
theorem exists_generators_of_quotients (A : Subalgebra ℤ K) [Module.Finite ℤ A]
    {k : ℕ} (hk : 2 ≤ k) (x : A)
    (hx : IntermediateField.adjoin ℚ ({x.val} : Set K) = ⊤)
    (hloc : ∀ p : ℕ, p.Prime → ∃ v : Fin k → A ⧸ Ideal.span {(p : A)},
      Algebra.adjoin ℤ (Set.range v) = ⊤) :
    ∃ v : Fin k → A, Algebra.adjoin ℤ (Set.range v) = ⊤ := by
  classical
  choose g hg using hloc
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  let π := fun p : ℕ => Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : A)})
  let n := Nat.card (A ⧸ (Algebra.adjoin ℤ ({x} : Set A)).toSubmodule)
  have hn : 0 < n := by
    let _ := finite_quotient_adjoin_of_primitive A x hx
    exact Nat.card_pos
  obtain ⟨a, ha⟩ := lift_mod_prime_divisors n (fun p hp => g p hp i₀)
  obtain ⟨b, hy⟩ := exists_primitive_in_progression A x hx a hn
  let y := a + (n : A) * b
  have hy₀ (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : π p y = g p hp i₀ := by
    have hn0 : π p (n : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hpn.natCast)
    dsimp only [y]
    rw [map_add, map_mul, hn0, zero_mul, add_zero]
    exact ha p hp hpn hn.ne'
  let m := Nat.card (A ⧸ (Algebra.adjoin ℤ ({y} : Set A)).toSubmodule)
  have hm : 0 < m := by
    let _ := finite_quotient_adjoin_of_primitive A y hy
    exact Nat.card_pos
  choose w hw using (fun i : Fin k => lift_mod_prime_divisors m
    (fun p hp => if p ∣ n then g p hp i else π p x))
  let v : Fin k → A := fun i => if i = i₀ then y else w i
  refine ⟨v, subalgebra_eq_top_of_surjective_mod_primes _ hm ?_ ?_⟩
  · have hle : Algebra.adjoin ℤ ({y} : Set A) ≤ Algebra.adjoin ℤ (Set.range v) := by
      apply Algebra.adjoin_mono
      exact Set.singleton_subset_iff.mpr ⟨i₀, by simp [v]⟩
    exact fun z => hle (nsmul_mem_of_quotient_card _ z)
  · intro p hp hpm
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    by_cases hpn : p ∣ n
    · have heq : π p ∘ v = g p hp := by
        funext i
        by_cases hi : i = i₀
        · subst i
          simpa only [Function.comp_apply, v, ↓reduceIte] using hy₀ p hp hpn
        · simpa only [Function.comp_apply, v, hi, hpn, ↓reduceIte] using hw i p hp hpm hm.ne'
      rw [show (Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : A)})) ∘ v = _ from heq]
      exact hg p hp
    · apply top_unique
      rw [← adjoin_mod_of_coprime_index x (hp.coprime_iff_not_dvd.mpr hpn)]
      apply Algebra.adjoin_mono
      refine Set.singleton_subset_iff.mpr ⟨i₁, ?_⟩
      simpa only [Function.comp_apply, v, hne, hpn, ↓reduceIte] using hw i₁ p hp hpm hm.ne'

/-- In an order with fraction field K, finite index of the subalgebra
generated by x already implies that x is a primitive element of K. -/
theorem primitive_of_finite_quotient_adjoin (A : Subalgebra ℤ K) [IsFractionRing A K]
    (x : A) (hx : Finite (A ⧸ (Algebra.adjoin ℤ ({x} : Set A)).toSubmodule)) :
    IntermediateField.adjoin ℚ ({x.val} : Set K) = ⊤ := by
  let B := Algebra.adjoin ℤ ({x} : Set A)
  let E := IntermediateField.adjoin ℚ ({x.val} : Set K)
  have hle : B ≤ (E.toSubalgebra.restrictScalars ℤ).comap A.val := by
    apply Algebra.adjoin_le
    exact Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ x.val)
  let n := Nat.card (A ⧸ B.toSubmodule)
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmem (z : A) : A.val z ∈ E := by
    have hz : A.val (n • z) ∈ E := hle (nsmul_mem_of_quotient_card B z)
    rw [map_nsmul, nsmul_eq_mul] at hz
    simpa only [mul_div_cancel_left₀ _ hn] using E.div_mem hz (E.natCast_mem n)
  apply top_unique
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
  exact E.div_mem (hmem a) (hmem b)

/-- Local-to-global generation in the finite-index formulation. -/
theorem exists_generators_of_quotients_of_finite_index (A : Subalgebra ℤ K)
    [Module.Finite ℤ A] [IsFractionRing A K] {k : ℕ} (hk : 2 ≤ k) (x : A)
    (hx : Finite (A ⧸ (Algebra.adjoin ℤ ({x} : Set A)).toSubmodule))
    (hloc : ∀ p : ℕ, p.Prime → ∃ v : Fin k → A ⧸ Ideal.span {(p : A)},
      Algebra.adjoin ℤ (Set.range v) = ⊤) :
    ∃ v : Fin k → A, Algebra.adjoin ℤ (Set.range v) = ⊤ :=
  exists_generators_of_quotients A hk x (primitive_of_finite_quotient_adjoin A x hx) hloc

end NumberField

end RSFBase

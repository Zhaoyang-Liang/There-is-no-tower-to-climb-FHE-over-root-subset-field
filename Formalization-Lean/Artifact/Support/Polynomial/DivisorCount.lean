import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-! # Counting monic divisors by their lower coefficients and by reflection -/

namespace RSFBase

open Polynomial

variable {F : Type*} [Field F] {k d m : ℕ}

/-- All monic divisors of f of degree k, counted without multiplicity. -/
def monicDivisorsOfDegree (f : F[X]) (k : ℕ) : Set F[X] :=
  {p | p.IsMonicOfDegree k ∧ p ∣ f}

/-- The coefficients below the leading term determine a monic polynomial. -/
theorem lowerCoefficients_injOn {s : Set F[X]} (hs : ∀ p ∈ s, p.IsMonicOfDegree k) :
    Set.InjOn (fun p : F[X] => fun i : Fin k => p.coeff i.val) s := by
  intro p hp q hq he
  ext n
  rcases lt_or_ge n k with h | h
  · exact congrFun he ⟨n, h⟩
  · exact (hs p hp).coeff_eq (hs q hq) h

/-- Reflection in the argument, normalized to preserve monicity at degree k. -/
noncomputable def reflectMonic (k : ℕ) (p : F[X]) : F[X] := (-1) ^ k * p.comp (-X)

theorem reflectMonic_injective (k : ℕ) :
    Function.Injective (reflectMonic (F := F) k) := by
  intro p q he
  have e : p.comp (-X) = q.comp (-X) :=
    mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) he
  exact (comp_neg_X_comp_neg_X p).symm.trans
    ((congrArg (fun r => Polynomial.comp r (-X)) e).trans (comp_neg_X_comp_neg_X q))

theorem reflectMonic_isMonicOfDegree {p : F[X]} (hp : p.IsMonicOfDegree k) :
    (reflectMonic k p).IsMonicOfDegree k := by
  rw [reflectMonic, ← hp.natDegree_eq]
  refine ⟨?_, hp.monic.neg_one_pow_natDegree_mul_comp_neg_X⟩
  rw [natDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (mt comp_neg_X_eq_zero_iff.mp hp.monic.ne_zero), natDegree_pow, natDegree_neg,
    natDegree_one, mul_zero, zero_add, natDegree_eq_of_degree_eq (degree_comp_neg_X (p := p))]

theorem reflectMonic_dvd_comp_neg_X {p f : F[X]} (hp : p ∣ f) (k : ℕ) :
    reflectMonic k p ∣ f.comp (-X) := by
  have hd : p.comp (-X) ∣ f.comp (-X) := by
    rw [dvd_comp_neg_X_iff, comp_neg_X_comp_neg_X]
    exact hp
  simpa only [reflectMonic, one_mul] using
    mul_dvd_mul (show (-1 : F[X]) ^ k ∣ 1 from (isUnit_neg_one.pow k).dvd) hd

/-- Reflection separates the divisors when f and f(-X) have no common root
in any extension. -/
theorem disjoint_reflectMonic (f : F[X]) (hk : 0 < k) (hf : IsCoprime f (f.comp (-X))) :
    Disjoint (monicDivisorsOfDegree f k) (reflectMonic k '' monicDivisorsOfDegree f k) := by
  rw [Set.disjoint_left]
  rintro _ hp ⟨q, hq, rfl⟩
  have hu := hf.isUnit_of_dvd' hp.2 (reflectMonic_dvd_comp_neg_X hq.2 k)
  exact hk.ne' (hp.1.natDegree_eq.symm.trans (natDegree_eq_zero_of_isUnit hu))

/-- For an even exponent, the difference of the two trinomials is twice X.
The constant term then gives a unit in their ideal. -/
theorem trinomial_coprime_comp_neg_X (hm : 0 < m) (he : Even m)
    (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    let f : F[X] := X ^ m - X + C a
    IsCoprime f (f.comp (-X)) := by
  intro f
  let I := Ideal.span {f, f.comp (-X)}
  have hf : f ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hf' : f.comp (-X) ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hd : f.comp (-X) - f = C 2 * X := by
    unfold f
    rw [add_comp, sub_comp, X_pow_comp, he.neg_pow, X_comp, C_comp, C_ofNat]
    ring
  have hX : X ∈ I := by
    have h : C 2 * X ∈ I := hd ▸ I.sub_mem hf' hf
    have hu : (C (2 : F) : F[X]) ∣ 1 := ((isUnit_iff_ne_zero.mpr h2).map C).dvd
    exact I.mem_of_dvd (by simpa only [one_mul] using mul_dvd_mul_right hu X) h
  have hC : C a ∈ I := by
    have hw := I.sub_mem hf (I.sub_mem (I.mem_of_dvd (dvd_pow_self _ hm.ne') hX) hX)
    simpa only [f, add_sub_cancel_left] using hw
  exact Ideal.mem_span_pair.mp (I.mem_of_dvd ((isUnit_iff_ne_zero.mpr ha).map C).dvd hC)

variable [Finite F]

theorem finite_monicDivisorsOfDegree (f : F[X]) (k : ℕ) :
    (monicDivisorsOfDegree f k).Finite :=
  Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) (lowerCoefficients_injOn (k := k)
    (fun _ hp => hp.1)) Set.finite_univ

theorem ncard_monic_polynomials_le {s : Set F[X]} (hs : ∀ p ∈ s, p.IsMonicOfDegree k) :
    s.ncard ≤ Nat.card F ^ k := by
  have h := Set.ncard_le_ncard_of_injOn _ (fun _ _ => Set.mem_univ _) (lowerCoefficients_injOn hs)
  rwa [Set.ncard_univ, Nat.card_fun, Nat.card_fin] at h

/-- Monic divisors of positive degree occupy at most half the coefficient tuples. -/
theorem ncard_monicDivisorsOfDegree_le_half (f : F[X]) (hk : 0 < k)
    (hf : IsCoprime f (f.comp (-X))) :
    (monicDivisorsOfDegree f k).ncard ≤ Nat.card F ^ k / 2 := by
  let s := monicDivisorsOfDegree f k
  have hle : (s ∪ reflectMonic k '' s).ncard ≤ Nat.card F ^ k := by
    apply ncard_monic_polynomials_le
    rintro p (hp | ⟨q, hq, rfl⟩)
    · exact hp.1
    · exact reflectMonic_isMonicOfDegree hq.1
  have hs := finite_monicDivisorsOfDegree f k
  rw [Set.ncard_union_eq (disjoint_reflectMonic f hk hf) hs (hs.image _),
    Set.ncard_image_of_injective _ (reflectMonic_injective k)] at hle
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [Nat.mul_two]; exact hle)

/-- Removing a specified monic factor of degree d leaves at most q^(k-d) choices. -/
theorem ncard_monicDivisorsOfDegree_multiple (f : F[X]) {g : F[X]} (hg : g.IsMonicOfDegree d)
    (hdk : d ≤ k) :
    {p ∈ monicDivisorsOfDegree f k | g ∣ p}.ncard ≤ Nat.card F ^ (k - d) := by
  let s := {p ∈ monicDivisorsOfDegree f k | g ∣ p}
  let divG : F[X] → F[X] := fun p => p /ₘ g
  have he (p : F[X]) (hp : p ∈ s) : g * divG p = p := by
    obtain ⟨q, rfl⟩ := hp.2
    rw [show divG (g * q) = g * q /ₘ g from rfl, mul_divByMonic_cancel_left _ hg.monic]
  have hi : Set.InjOn divG s := fun p hp q hq h =>
    (he p hp).symm.trans ((congrArg (g * ·) h).trans (he q hq))
  rw [show {p ∈ monicDivisorsOfDegree f k | g ∣ p} = s from rfl, ← hi.ncard_image]
  apply ncard_monic_polynomials_le
  rintro _ ⟨p, hp, rfl⟩
  apply hg.of_mul_left
  rw [he p hp, Nat.add_sub_of_le hdk]
  exact hp.1.1

theorem ncard_monicDivisorsOfDegree_linear (f : F[X]) (a : F) (hk : 0 < k) :
    {p ∈ monicDivisorsOfDegree f k | X - C a ∣ p}.ncard ≤ Nat.card F ^ (k - 1) :=
  ncard_monicDivisorsOfDegree_multiple f ⟨natDegree_X_sub_C a, monic_X_sub_C a⟩ hk

end RSFBase

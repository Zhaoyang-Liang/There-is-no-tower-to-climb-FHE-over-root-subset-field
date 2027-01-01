import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Balanced digits in a finite integral basis

Lean's built-in balanced division provides the individual digits. For an
odd radix, each prefix of length n is exactly the centered residue modulo
the n-th power of the radix. Transport through a basis gives exact lifts
and expansions in the principal-ideal quotient.
-/

namespace RSFBase
open Module
variable {L G n : ℕ} {t u : ℤ}

/-- The half-open balanced residue supplied by Lean's integer division.
For odd moduli both endpoints of the symmetric interval are excluded. -/
abbrev centered (L : ℕ) (t : ℤ) : ℤ := t.bmod L

/-- Strict membership in the interval (−L/2, L/2), stated over the integers. -/
def IsCentered (L : ℕ) (t : ℤ) : Prop := 2 * |t| < (L : ℤ)

theorem centered_modEq (L : ℕ) (t : ℤ) : centered L t ≡ t [ZMOD (L : ℤ)] :=
  Int.bmod_emod

theorem centered_eq_iff (hL : Odd L) :
    centered L t = u ↔ IsCentered L u ∧ u ≡ t [ZMOD (L : ℤ)] := by
  rw [centered, Int.bmod_eq_iff hL.pos, Int.modEq_iff_dvd, ← neg_sub u t,
    dvd_neg, IsCentered,
    show 2 * |u| = |2 * u| by rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)],
    abs_lt]
  obtain ⟨k, hk⟩ := hL
  omega

theorem centered_bound (hL : Odd L) (t : ℤ) : IsCentered L (centered L t) :=
  ((centered_eq_iff hL).mp rfl).1

theorem centered_eq_self (hL : Odd L) (ht : IsCentered L t) : centered L t = t :=
  (centered_eq_iff hL).mpr ⟨ht, Int.ModEq.refl t⟩

theorem centered_unique (hL : Odd L) (ht : IsCentered L t) (hu : IsCentered L u)
    (h : t ≡ u [ZMOD (L : ℤ)]) : t = u :=
  ((centered_eq_iff hL).mpr ⟨ht, h⟩).symm.trans (centered_eq_self hL hu)

theorem IsCentered.mono (ht : IsCentered L t) (h : L ≤ G) : IsCentered G t :=
  ht.trans_le (Int.ofNat_le.mpr h)

/-- The quotient remaining after removing the first j balanced digits. -/
def digitQuot (G : ℕ) (t : ℤ) : ℕ → ℤ
  | 0 => t
  | j + 1 => (digitQuot G t j).bdiv G

/-- Digits are indexed from the least significant one, starting at zero. -/
def balancedDigit (G : ℕ) (t : ℤ) (j : ℕ) : ℤ := centered G (digitQuot G t j)

theorem balancedDigit_bound (hG : Odd G) (t : ℤ) (j : ℕ) :
    IsCentered G (balancedDigit G t j) := centered_bound hG _

theorem balancedDigit_step (G : ℕ) (t : ℤ) (j : ℕ) :
    balancedDigit G t j + (G : ℤ) * digitQuot G t (j + 1) = digitQuot G t j :=
  Int.bmod_add_bdiv _ _

theorem digitQuot_succ (hG : 0 < G) (t : ℤ) (j : ℕ) :
    digitQuot G t (j + 1) = (digitQuot G t j - balancedDigit G t j) / G := by
  rw [← eq_sub_of_add_eq' (balancedDigit_step G t j),
    Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr hG.ne')]

/-- The low digits plus the shifted remaining quotient reconstruct t. -/
theorem balancedDigit_sum_add_quot (G : ℕ) (t : ℤ) (n : ℕ) :
    (∑ j : Fin n, (G : ℤ) ^ j.val * balancedDigit G t j.val) +
      (G : ℤ) ^ n * digitQuot G t n = t := by
  induction n with
  | zero => simp [digitQuot]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    rw [add_assoc, mul_assoc, ← mul_add, balancedDigit_step, ih]

/-- A balanced block modulo L and one more balanced digit
lie in the centered interval for the product modulus. -/
theorem IsCentered.add_mul (ht : IsCentered L t) (hu : IsCentered G u) :
    IsCentered (L * G) (t + (L : ℤ) * u) := by
  unfold IsCentered at *
  rw [Nat.cast_mul]
  have hu' : 2 * |u| ≤ (G : ℤ) - 1 := by omega
  calc
    2 * |t + (L : ℤ) * u| ≤ 2 * (|t| + |(L : ℤ) * u|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide)
    _ = 2 * |t| + (L : ℤ) * (2 * |u|) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg L)]; ring
    _ < (L : ℤ) + (L : ℤ) * ((G : ℤ) - 1) :=
      add_lt_add_of_lt_of_le ht (mul_le_mul_of_nonneg_left hu' (Int.natCast_nonneg L))
    _ = (L : ℤ) * G := by ring

theorem balancedDigit_sum_bound (hG : Odd G) (t : ℤ) (n : ℕ) :
    IsCentered (G ^ n) (∑ j : Fin n, (G : ℤ) ^ j.val * balancedDigit G t j.val) := by
  induction n with
  | zero => simp [IsCentered]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simpa only [Fin.val_castSucc, Fin.val_last, Nat.cast_pow] using
      ih.add_mul (balancedDigit_bound hG t n)

/-- Every prefix is the centered residue for its exact place-value modulus. -/
theorem balancedDigit_sum_eq_centered (hG : Odd G) (t : ℤ) (n : ℕ) :
    (∑ j : Fin n, (G : ℤ) ^ j.val * balancedDigit G t j.val) = centered (G ^ n) t := by
  refine ((centered_eq_iff hG.pow).mpr ⟨balancedDigit_sum_bound hG t n, ?_⟩).symm
  rw [Int.modEq_iff_dvd, ← eq_sub_of_add_eq' (balancedDigit_sum_add_quot G t n),
    Nat.cast_pow]
  exact dvd_mul_right _ _

/-- The length n suffices as soon as the initial interval fits in Gⁿ. -/
theorem balancedDigit_sum (hG : Odd G) (hlen : L ≤ G ^ n) (ht : IsCentered L t) :
    (∑ j : Fin n, (G : ℤ) ^ j.val * balancedDigit G t j.val) = t := by
  rw [balancedDigit_sum_eq_centered hG, centered_eq_self hG.pow (ht.mono hlen)]

theorem digitQuot_eq_zero (hG : Odd G) (hlen : L ≤ G ^ n) (ht : IsCentered L t) :
    digitQuot G t n = 0 := by
  have h := balancedDigit_sum_add_quot G t n
  rw [balancedDigit_sum hG hlen ht, add_eq_left] at h
  exact (mul_eq_zero.mp h).resolve_left
    (pow_ne_zero _ (Int.ofNat_ne_zero.mpr hG.pos.ne'))

theorem balancedDigit_sum_clog (hG : Odd G) (hG3 : 3 ≤ G) (ht : IsCentered L t) :
    (∑ j : Fin (Nat.clog G L), (G : ℤ) ^ j.val * balancedDigit G t j.val) = t :=
  balancedDigit_sum hG (Nat.le_pow_clog (by omega) L) ht

noncomputable section
variable {ι R : Type*}

section Coordinates
variable [AddCommGroup R] (b : Basis ι ℤ R)

/-- Coordinatewise membership in the centered interval. -/
def BasisCentered (L : ℕ) (x : R) : Prop := ∀ i, IsCentered L (b.repr x i)

variable [Finite ι]

/-- Center every integral coordinate in the chosen basis. -/
def basisCenter (L : ℕ) (x : R) : R := b.equivFun.symm fun i => centered L (b.repr x i)

/-- The vector of digits in position j. -/
def basisDigit (G : ℕ) (x : R) (j : ℕ) : R :=
  b.equivFun.symm fun i => balancedDigit G (b.repr x i) j

/-- The vector of quotients remaining after j steps. -/
def basisDigitQuot (G : ℕ) (x : R) (j : ℕ) : R :=
  b.equivFun.symm fun i => digitQuot G (b.repr x i) j

@[simp] theorem repr_basisCenter (L : ℕ) (x : R) (i : ι) :
    b.repr (basisCenter b L x) i = centered L (b.repr x i) := by
  rw [basisCenter, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem repr_basisDigit (G : ℕ) (x : R) (j : ℕ) (i : ι) :
    b.repr (basisDigit b G x j) i = balancedDigit G (b.repr x i) j := by
  rw [basisDigit, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem repr_basisDigitQuot (G : ℕ) (x : R) (j : ℕ) (i : ι) :
    b.repr (basisDigitQuot b G x j) i = digitQuot G (b.repr x i) j := by
  rw [basisDigitQuot, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem basisCenter_bound (hL : Odd L) (x : R) : BasisCentered b L (basisCenter b L x) := by
  intro i
  rw [repr_basisCenter]
  exact centered_bound hL _

theorem basisCenter_eq_self (hL : Odd L) {x : R} (hx : BasisCentered b L x) :
    basisCenter b L x = x := by
  apply b.ext_elem
  intro i
  rw [repr_basisCenter, centered_eq_self hL (hx i)]

theorem basisDigit_bound (hG : Odd G) (x : R) (j : ℕ) :
    BasisCentered b G (basisDigit b G x j) := by
  intro i
  rw [repr_basisDigit]
  exact balancedDigit_bound hG _ _

@[simp] theorem basisDigitQuot_zero (G : ℕ) (x : R) : basisDigitQuot b G x 0 = x := by
  apply b.ext_elem
  intro i
  rw [repr_basisDigitQuot, digitQuot]

theorem basisDigit_eq_center (G : ℕ) (x : R) (j : ℕ) :
    basisDigit b G x j = basisCenter b G (basisDigitQuot b G x j) := by
  apply b.ext_elem
  intro i
  rw [repr_basisDigit, repr_basisCenter, repr_basisDigitQuot, balancedDigit]

theorem basisDigit_step (G : ℕ) (x : R) (j : ℕ) :
    basisDigit b G x j + (G : ℤ) • basisDigitQuot b G x (j + 1) = basisDigitQuot b G x j := by
  apply b.ext_elem
  intro i
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    repr_basisDigit, repr_basisDigitQuot, balancedDigit_step]

theorem basisDigitQuot_eq_zero (hG : Odd G) (hlen : L ≤ G ^ n) {x : R}
    (hx : BasisCentered b L x) : basisDigitQuot b G x n = 0 := by
  apply b.ext_elem
  intro i
  rw [repr_basisDigitQuot, digitQuot_eq_zero hG hlen (hx i), map_zero, Finsupp.zero_apply]

theorem basisDigit_sum_smul (hG : Odd G) (hlen : L ≤ G ^ n) {x : R}
    (hx : BasisCentered b L x) :
    (∑ j : Fin n, (G : ℤ) ^ j.val • basisDigit b G x j.val) = x := by
  apply b.ext_elem
  intro i
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    repr_basisDigit]
  exact balancedDigit_sum hG hlen (hx i)

end Coordinates

section Ring
variable [CommRing R] [Finite ι] (b : Basis ι ℤ R)

/-- Centering changes an element by a multiple of the modulus. -/
theorem dvd_basisCenter_sub (L : ℕ) (x : R) : (L : R) ∣ basisCenter b L x - x := by
  refine ⟨-basisDigitQuot b L x 1, ?_⟩
  rw [mul_neg, ← Int.cast_natCast, ← zsmul_eq_mul]
  apply b.ext_elem
  intro i
  simp only [map_sub, map_neg, map_smul, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply,
    smul_eq_mul, repr_basisCenter, repr_basisDigitQuot, digitQuot, centered,
    Int.bmod_eq_self_sub_mul_bdiv, sub_right_comm, sub_self, zero_sub]

theorem mk_basisCenter (L : ℕ) (x : R) :
    Ideal.Quotient.mk (Ideal.span {(L : R)}) (basisCenter b L x) =
      Ideal.Quotient.mk (Ideal.span {(L : R)}) x :=
  Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (dvd_basisCenter_sub b L x))

theorem basisCenter_eq_of_dvd {x y : R} (h : (L : R) ∣ x - y) :
    basisCenter b L x = basisCenter b L y := by
  obtain ⟨z, hz⟩ := h
  rw [← Int.cast_natCast, ← zsmul_eq_mul] at hz
  apply b.ext_elem
  intro i
  have he : b.repr y i ≡ b.repr x i [ZMOD (L : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨b.repr z i, ?_⟩
    simpa only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] using
      congrArg (fun a => b.repr a i) hz
  rw [repr_basisCenter, repr_basisCenter]
  exact (Int.emod_bmod _ _).symm.trans
    ((congrArg (fun a => Int.bmod a L) he.symm).trans (Int.emod_bmod _ _))

/-- A residue class has at most one representative with all coordinates centered. -/
theorem basisCenter_unique (hL : Odd L) {x y : R}
    (hx : BasisCentered b L x) (hy : BasisCentered b L y) (h : (L : R) ∣ x - y) : x = y := by
  simpa only [basisCenter_eq_self b hL hx, basisCenter_eq_self b hL hy] using
    basisCenter_eq_of_dvd b h

theorem basisDigit_sum (hG : Odd G) (hlen : L ≤ G ^ n) {x : R} (hx : BasisCentered b L x) :
    (∑ j : Fin n, (G : R) ^ j.val * basisDigit b G x j.val) = x := by
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast] using
    basisDigit_sum_smul b hG hlen hx

/-- Center first, then expand exactly in the ring. -/
theorem basisDigit_sum_center (hL : Odd L) (hG : Odd G) (hlen : L ≤ G ^ n) (x : R) :
    (∑ j : Fin n, (G : R) ^ j.val * basisDigit b G (basisCenter b L x) j.val) =
      basisCenter b L x := basisDigit_sum b hG hlen (basisCenter_bound b hL x)

/-- The digit expansion represents the original element in the quotient by L. -/
theorem basisDigit_sum_quotient (hL : Odd L) (hG : Odd G) (hlen : L ≤ G ^ n) (x : R) :
    (∑ j : Fin n, (G : R ⧸ Ideal.span {(L : R)}) ^ j.val *
      Ideal.Quotient.mk _ (basisDigit b G (basisCenter b L x) j.val)) =
        Ideal.Quotient.mk _ x := by
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {(L : R)}))
    (basisDigit_sum_center b hL hG hlen x)
  simpa only [map_sum, map_mul, map_pow, map_natCast, mk_basisCenter] using h

/-- The centered lift of an arbitrary residue class, with the representative
independence discharged by the coordinate congruence lemma. -/
def basisCenteredLift (L : ℕ) (x : R ⧸ Ideal.span {(L : R)}) : R :=
  Quotient.liftOn x (basisCenter b L) fun _ _ h =>
    basisCenter_eq_of_dvd b (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound h)))

@[simp] theorem basisCenteredLift_mk (L : ℕ) (x : R) :
    basisCenteredLift b L (Ideal.Quotient.mk _ x) = basisCenter b L x := rfl

@[simp] theorem mk_basisCenteredLift (L : ℕ) (x : R ⧸ Ideal.span {(L : R)}) :
    Ideal.Quotient.mk _ (basisCenteredLift b L x) = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact mk_basisCenter b L x

theorem basisCenteredLift_bound (hL : Odd L) (x : R ⧸ Ideal.span {(L : R)}) :
    BasisCentered b L (basisCenteredLift b L x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact basisCenter_bound b hL x

/-- The canonical length is the ceiling logarithm from the radix convention. -/
theorem basisDigit_sum_lift_clog (hL : Odd L) (hG : Odd G) (hG3 : 3 ≤ G)
    (x : R ⧸ Ideal.span {(L : R)}) :
    (∑ j : Fin (Nat.clog G L), (G : R ⧸ Ideal.span {(L : R)}) ^ j.val *
      Ideal.Quotient.mk _ (basisDigit b G (basisCenteredLift b L x) j.val)) = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact basisDigit_sum_quotient b hL hG (Nat.le_pow_clog (by omega) L) x

end Ring
end

end RSFBase

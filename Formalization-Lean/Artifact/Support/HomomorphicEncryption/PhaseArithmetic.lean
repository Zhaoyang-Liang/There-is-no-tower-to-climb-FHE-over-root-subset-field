import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! # Congruences of fractional expressions and componentwise rounding

For a coefficient ring R mapped to a field K, two elements of K are
congruent modulo n precisely when their difference belongs to n times
the image of R. Modulo the principal ideal of K itself would be vacuous.
-/

namespace RSFBase.HomomorphicEncryption

variable {R K : Type*} [CommRing R] [Field K] {n m p : ℕ}

/-- A representative function need only preserve the class of its argument.
Its choice of interval is irrelevant to phase identities. -/
structure Reduction (R : Type*) [CommRing R] where
  rep : ℕ → R → R
  dvd_sub : ∀ (n : ℕ) (x : R), (n : R) ∣ rep n x - x

instance : CoeFun (Reduction R) (fun _ => ℕ → R → R) := ⟨Reduction.rep⟩

/-- Equality in the coefficient ring modulo nR is ordinary divisibility. -/
theorem residue_eq_iff (n : ℕ) (x y : R) :
    Ideal.Quotient.mk (Ideal.span {(n : R)}) x =
      Ideal.Quotient.mk (Ideal.span {(n : R)}) y ↔ (n : R) ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- A representative modulo m can also be used modulo every divisor n. -/
theorem Reduction.residue (red : Reduction R) (h : n ∣ m) (x : R) :
    Ideal.Quotient.mk (Ideal.span {(n : R)}) (red m x) =
      Ideal.Quotient.mk (Ideal.span {(n : R)}) x :=
  (residue_eq_iff n _ _).mpr (dvd_trans h.natCast (red.dvd_sub m x))

/-- Fractional congruence modulo n times the integral coefficient ring. -/
def Congr (φ : R →+* K) (n : ℕ) (x y : K) : Prop := ∃ a : R, x - y = (n : K) * φ a

namespace Congr
variable {φ : R →+* K} {x y z w : K}

@[refl] theorem refl (φ : R →+* K) (n : ℕ) (x : K) : Congr φ n x x :=
  ⟨0, by simp⟩

@[symm] theorem symm (h : Congr φ n x y) : Congr φ n y x := by
  obtain ⟨a, ha⟩ := h
  exact ⟨-a, by rw [map_neg, mul_neg, ← ha, neg_sub]⟩

theorem trans (h : Congr φ n x y) (h' : Congr φ n y z) : Congr φ n x z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a + b, by rw [map_add, mul_add, ← ha, ← hb]; ring⟩

theorem add (h : Congr φ n x y) (h' : Congr φ n z w) : Congr φ n (x + z) (y + w) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a + b, by rw [map_add, mul_add, ← ha, ← hb]; ring⟩

theorem add_left (h : Congr φ n x y) (z : K) : Congr φ n (z + x) (z + y) :=
  (refl φ n z).add h

theorem add_right (h : Congr φ n x y) (z : K) : Congr φ n (x + z) (y + z) :=
  h.add (refl φ n z)

theorem mul_integral (h : Congr φ n x y) (a : R) :
    Congr φ n (x * φ a) (y * φ a) := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b * a, by rw [← sub_mul, hb, map_mul, mul_assoc]⟩

theorem of_dvd_sub (φ : R →+* K) {a b : R} (h : (n : R) ∣ a - b) :
    Congr φ n (φ a) (φ b) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [← map_sub, hc, map_mul, map_natCast]⟩

theorem map_iff_dvd_sub (hφ : Function.Injective φ) (a b : R) :
    Congr φ n (φ a) (φ b) ↔ (n : R) ∣ a - b := by
  refine ⟨?_, of_dvd_sub φ⟩
  rintro ⟨c, hc⟩
  exact ⟨c, hφ (by rw [map_sub, hc, map_mul, map_natCast])⟩

variable [CharZero K]

/-- Dividing a congruence modulo p·n by p leaves a congruence modulo n. -/
theorem div_left (h : Congr φ (p * n) x y) (hp : 0 < p) :
    Congr φ n (x / (p : K)) (y / (p : K)) := by
  obtain ⟨a, ha⟩ := h
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  refine ⟨a, ?_⟩
  rw [← sub_div, ha, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _ hp']

/-- The scale change n/m sends mR into nR, without a divisibility requirement. -/
theorem scale (h : Congr φ m x y) (hm : 0 < m) (n : ℕ) :
    Congr φ n ((n : K) / m * x) ((n : K) / m * y) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  rw [← mul_sub, ha, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

end Congr

/-- The linear phase of a pair. -/
def phase (s : R) (c : R × R) : R := c.1 + c.2 * s

theorem phase_add (s : R) (c d : R × R) : phase s (c + d) = phase s c + phase s d := by
  simp only [phase, Prod.fst_add, Prod.snd_add]
  ring

/-- Reduce each component independently. -/
def reducePair (red : Reduction R) (n : ℕ) (c : R × R) : R × R :=
  (red n c.1, red n c.2)

theorem phase_reducePair (red : Reduction R) (n : ℕ) (s : R) (c : R × R) :
    (n : R) ∣ phase s (reducePair red n c) - phase s c := by
  rw [← residue_eq_iff]
  simp only [phase, reducePair, map_add, map_mul, red.residue (dvd_refl n)]

/-- Rounding a field element gives an integral element. Errors are measured
before reducing the rounded result modulo the output modulus. -/
def roundError (φ : R →+* K) (round : K → R) (x : K) : K := φ (round x) - x

def pairError (φ : R →+* K) (round : K → R) (s : R) (u : K × K) : K :=
  roundError φ round u.1 + roundError φ round u.2 * φ s

def roundPair (red : Reduction R) (round : K → R) (n : ℕ) (u : K × K) : R × R :=
  reducePair red n (round u.1, round u.2)

/-- The effect of arbitrary componentwise rounding is the phase of the two
rounding errors. No stochastic or magnitude hypothesis is needed. -/
theorem roundPair_phase (red : Reduction R) (φ : R →+* K) (round : K → R)
    (n : ℕ) (s : R) (u : K × K) :
    Congr φ n (φ (phase s (roundPair red round n u))) (phase (φ s) u + pairError φ round s u) := by
  have he : phase (φ s) u + pairError φ round s u = φ (phase s (round u.1, round u.2)) := by
    simp only [phase, pairError, roundError, map_add, map_mul]
    ring
  rw [he]
  exact Congr.of_dvd_sub φ (phase_reducePair red n s _)

end RSFBase.HomomorphicEncryption

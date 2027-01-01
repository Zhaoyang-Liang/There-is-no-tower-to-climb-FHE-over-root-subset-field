import Artifact.Support.Analysis.RoundTiesToEven
import Artifact.Support.HomomorphicEncryption.PhaseArithmetic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Module

/-! # Rounding in the integral basis of an order

The finite integral basis extends to a basis of the fraction field over ℚ.
This realizes coefficientwise rounding in the same field where fractional
phase congruences are interpreted.
-/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module
open scoped nonZeroDivisors

variable {R K κ : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] [Finite κ]
  (b : Basis κ ℤ R)

/-- Coordinates in the localized integral basis, embedded in the reals. -/
def basisCoordinate (x : K) (i : κ) : ℝ :=
  letI : Module.Finite ℤ R := Module.Finite.of_basis b
  ((b.localizationLocalization ℚ ℤ⁰ K).repr x i : ℚ)

@[simp] theorem basisCoordinate_algebraMap (x : R) (i : κ) :
    basisCoordinate b (algebraMap R K x) i = (b.repr x i : ℝ) := by
  let : Module.Finite ℤ R := Module.Finite.of_basis b
  simp only [basisCoordinate, Basis.localizationLocalization_repr_algebraMap]
  exact Rat.cast_intCast _

theorem basisCoordinate_add (x y : K) (i : κ) :
    basisCoordinate b (x + y) i = basisCoordinate b x i + basisCoordinate b y i := by
  simp only [basisCoordinate, map_add, Finsupp.add_apply, Rat.cast_add]

theorem basisCoordinate_sub (x y : K) (i : κ) :
    basisCoordinate b (x - y) i = basisCoordinate b x i - basisCoordinate b y i := by
  simp only [basisCoordinate, map_sub, Finsupp.sub_apply, Rat.cast_sub]

theorem basisCoordinate_scale (m n : ℕ) (x : K) (i : κ) :
    basisCoordinate b ((m : K) * x / n) i = (m : ℝ) * basisCoordinate b x i / n := by
  have hx : (m : K) * x / n = ((m : ℚ) / n) • x := by
    rw [Algebra.smul_def, map_div₀, map_natCast, map_natCast, div_mul_eq_mul_div]
  rw [hx]
  simp only [basisCoordinate, map_smul, Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul,
    Rat.cast_div, Rat.cast_natCast, div_mul_eq_mul_div]

/-- Round each coefficient to the nearest integer, choosing the even integer at a tie. -/
def basisRound (x : K) : R :=
  b.equivFun.symm fun i => roundTiesToEven (basisCoordinate b x i)

@[simp] theorem repr_basisRound (x : K) (i : κ) :
    b.repr (basisRound b x) i = roundTiesToEven (basisCoordinate b x i) := by
  rw [basisRound, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem basisRound_even_of_half (x : K) (i : κ) (z : ℤ)
    (h : basisCoordinate b x i = (z : ℝ) + 1 / 2) :
    Even (b.repr (basisRound b x) i) := by
  rw [repr_basisRound, h]
  exact even_roundTiesToEven_half z

theorem basisRound_nearest (x : K) (a : R) (i : κ) :
    |basisCoordinate b x i - b.repr (basisRound b x) i| ≤
      |basisCoordinate b x i - b.repr a i| := by
  rw [repr_basisRound]
  exact roundTiesToEven_nearest _ _

theorem basisCoordinate_roundError (x : K) (i : κ) :
    basisCoordinate b (roundError (algebraMap R K) (basisRound b) x) i =
      (roundTiesToEven (basisCoordinate b x i) : ℝ) - basisCoordinate b x i := by
  rw [roundError, basisCoordinate_sub, basisCoordinate_algebraMap, repr_basisRound]

theorem abs_basisCoordinate_roundError (x : K) (i : κ) :
    |basisCoordinate b (roundError (algebraMap R K) (basisRound b) x) i| ≤ 1 / 2 := by
  rw [basisCoordinate_roundError, abs_sub_comm]
  exact abs_sub_roundTiesToEven _

@[simp] theorem basisRound_algebraMap (x : R) : basisRound b (algebraMap R K x) = x := by
  apply b.ext_elem
  intro i
  have h := basisRound_nearest b (algebraMap R K x) x i
  rw [basisCoordinate_algebraMap, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h
  exact_mod_cast h.symm

end RSFBase.HomomorphicEncryption

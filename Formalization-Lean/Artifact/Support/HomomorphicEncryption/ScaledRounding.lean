import Artifact.Support.Analysis.DoubleRounding
import Artifact.Support.HomomorphicEncryption.ProjectedRounding

/-! # Rescaling between integral residue rings

Suppose the factor r / p sends the input modulus L to the output modulus n.
For odd p the round-to-even result modulo n is independent of the input lift.
-/

noncomputable section
namespace RSFBase.HomomorphicEncryption
open Module

variable {r p L n : ℕ}

/-- The scaled argument is strictly less than half a unit from its nearest integer. -/
theorem round_scaled_odd_lt (hp : Odd p) (r : ℕ) (x : ℤ) :
    |(r : ℝ) * x / p - roundTiesToEven ((r : ℝ) * x / p)| < 1 / 2 := by
  simpa only [Int.cast_mul, Int.cast_natCast] using
    roundTiesToEven_div_odd_lt hp ((r : ℤ) * x)

/-- Changing the input lift by L times an integer shifts the rounded output by n
times that same integer. No inequality between the input and output moduli is needed. -/
theorem round_scaled_odd_shift (hp : Odd p) (h : r * L = p * n) (x z : ℤ) :
    roundTiesToEven ((r : ℝ) * ((x + (L : ℤ) * z : ℤ) : ℝ) / p) =
      roundTiesToEven ((r : ℝ) * x / p) + n * z := by
  have he : (r : ℤ) * (x + L * z) = r * x + p * (n * z) := by
    rw [mul_add, ← mul_assoc, ← Nat.cast_mul, h, Nat.cast_mul, mul_assoc]
  have ht := roundTiesToEven_div_odd_shift hp ((r : ℤ) * x) ((n : ℤ) * z)
  rw [← he] at ht
  simpa only [Int.cast_mul, Int.cast_natCast] using ht

variable {R ι : Type*} [CommRing R] [Finite ι] (b : Basis ι ℤ R)

/-- Exact translation formula in any finite integral basis. -/
theorem projectRow_rescale_shift (hp : Odd p) (h : r * L = p * n) (x z : R) :
    projectRow b r p (x + (L : R) * z) = projectRow b r p x + (n : R) * z := by
  apply b.ext_elem
  intro i
  rw [← Int.cast_natCast L, ← Int.cast_natCast n, ← zsmul_eq_mul, ← zsmul_eq_mul]
  simp only [repr_projectRow, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul]
  exact round_scaled_odd_shift hp h _ _

theorem basisCenter_projectRow_eq_of_dvd (hp : Odd p) (h : r * L = p * n)
    {x y : R} (hxy : (L : R) ∣ x - y) :
    basisCenter b n (projectRow b r p x) = basisCenter b n (projectRow b r p y) := by
  obtain ⟨z, hz⟩ := hxy
  rw [show x = y + (L : R) * z by rw [← hz, add_sub_cancel],
    projectRow_rescale_shift b hp h]
  exact basisCenter_eq_of_dvd b (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)

/-- The actual rescaling function from a residue class to the centered output. -/
def scaledRoundLift (r p L n : ℕ) (x : R ⧸ Ideal.span {(L : R)}) : R :=
  basisCenter b n (projectRow b r p (basisCenteredLift b L x))

theorem scaledRoundLift_mk (hp : Odd p) (h : r * L = p * n) (x : R) :
    scaledRoundLift b r p L n (Ideal.Quotient.mk _ x) = basisCenter b n (projectRow b r p x) :=
  basisCenter_projectRow_eq_of_dvd b hp h (dvd_basisCenter_sub b L x)

theorem repr_scaledRoundLift_mk (hp : Odd p) (h : r * L = p * n) (x : R) (i : ι) :
    b.repr (scaledRoundLift b r p L n (Ideal.Quotient.mk _ x)) i =
      centered n (roundTiesToEven ((r : ℝ) * b.repr x i / p)) := by
  rw [scaledRoundLift_mk b hp h, repr_basisCenter, repr_projectRow]

end RSFBase.HomomorphicEncryption

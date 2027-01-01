import Artifact.Support.Analysis.GaussianArea
import Artifact.Support.Probability.EvenMoments

/-! # Exact integral bounds for the rounded sampling distribution

Scale each endpoint x to j = 10 x. Then x²/(2σ²) = j²/2048.
The integer recurrence clears all denominators of the integrated
Taylor polynomial, including the factor 2l+1 in each term.
-/

noncomputable section
namespace RSF.Rounded
open RSFBase
open scoped Nat

def denominator (n : ℕ) : ℕ := 10 * 2048^n * n ! * (2*n+1)‼

def numerator (j : ℕ) : ℕ → ℤ
  | 0 => j
  | n+1 => 2048 * ((n:ℤ)+1) * (2*n+3:ℤ) * numerator j n +
      j * (-(j:ℤ)^2)^(n+1) * ↑((2*n+1)‼)

def scale : ℕ := 10^20

def cutoff (k : ℕ) : ℕ := min (10*k+5) 192

def lo (k : ℕ) : ℕ :=
  (scale * numerator (cutoff k) 109 / (denominator 109 : ℤ)).toNat

def hi (k : ℕ) : ℕ := lo k + 1

def check (k : ℕ) : Prop :=
  (lo k:ℤ) * denominator 109 ≤ scale * numerator (cutoff k) 109 ∧
  (scale:ℤ) * numerator (cutoff k) 110 ≤ (hi k:ℤ) * denominator 110

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem endpoints_ok : ∀ k : Fin 20, check k.val := by
  unfold check
  decide +kernel

theorem denominator_pos (n : ℕ) : 0 < (denominator n : ℝ) := by
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.factorial_pos n))
    (Nat.doubleFactorial_pos _)

theorem numerator_eq (j n : ℕ) :
    (numerator j n : ℝ) = (denominator n : ℝ) * areaPoly n (512/25) (j/10) := by
  induction n with
  | zero => simp [numerator, denominator, areaPoly]; ring
  | succ n ih =>
    have hd : denominator (n+1) = 2048 * (n+1) * (2*n+3) * denominator n := by
      unfold denominator
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega, Nat.doubleFactorial_add_two,
        Nat.factorial_succ, pow_succ]
      ring
    have ha : areaPoly (n+1) (512/25) (j/10) =
        areaPoly n (512/25) (j/10) +
        j/10 * ((-(j:ℝ)^2)/2048)^(n+1) / (((n+1)!:ℝ)*(2*↑(n+1:ℕ)+1:ℝ)) := by
      unfold areaPoly
      rw [Finset.sum_range_succ, show -((j/10:ℝ)^2/(512/25)) = (-(j:ℝ)^2)/2048 by ring]
    rw [numerator, hd, ha]
    conv_rhs => rw [mul_add]
    push_cast
    rw [ih]
    congr 1
    · ring
    · rw [denominator, Nat.factorial_succ]
      push_cast
      rw [div_pow, pow_succ (2048:ℝ)]
      field_simp
      ring

def cut (k : ℕ) : ℝ := cutoff k / (10:ℝ)

def cum (k : ℕ) : ℝ := gaussianArea (512/25) (cut k)

theorem scale_pos : 0 < (scale:ℝ) := by unfold scale; positivity

theorem cum_bounds (k : ℕ) (hk : k < 20) :
    (lo k:ℝ) ≤ scale * cum k ∧ (scale:ℝ) * cum k ≤ hi k := by
  obtain ⟨h₁, h₂⟩ := endpoints_ok ⟨k,hk⟩
  have h₃ : (lo k:ℝ)*denominator 109 ≤ scale * (numerator (cutoff k) 109:ℝ) := by
    exact_mod_cast h₁
  have h₄ : (scale:ℝ)*numerator (cutoff k) 110 ≤ hi k * (denominator 110:ℝ) := by
    exact_mod_cast h₂
  rw [numerator_eq, mul_left_comm] at h₃ h₄
  have ha := (gaussianArea_bounds 54 (s := 512/25) (x := cut k) (by norm_num)
    (by unfold cut; positivity)).1
  have hb := (gaussianArea_bounds 55 (s := 512/25) (x := cut k) (by norm_num)
    (by unfold cut; positivity)).2
  rw [mul_comm (lo k:ℝ)] at h₃
  rw [mul_comm (hi k:ℝ)] at h₄
  exact ⟨(le_of_mul_le_mul_left h₃ (denominator_pos 109)).trans
      (mul_le_mul_of_nonneg_left ha scale_pos.le),
    (mul_le_mul_of_nonneg_left hb scale_pos.le).trans
      (le_of_mul_le_mul_left h₄ (denominator_pos 110))⟩

end RSF.Rounded

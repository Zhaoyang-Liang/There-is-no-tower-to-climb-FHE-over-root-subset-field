import Artifact.Support.HomomorphicEncryption.ScaledRounding

/-! # Output modulus and scale after the two rescaling passes -/

noncomputable section
namespace RSF
open Module RSFBase RSFBase.HomomorphicEncryption

variable {q r D ℓ : ℕ} {Δ : ℝ}

/-- B1 and B2 are exact divisions by D. B3 uses their output modulus unchanged. -/
theorem exit_modulus_divisions (q r ℓ : ℕ) (hD : 0 < D) :
    let M := q ^ 3 * D ^ 2 * r ^ (ℓ - 1)
    let L := q ^ 3 * r ^ (ℓ - 1)
    D ∣ M ∧ M / D = D * L ∧ D ∣ M / D ∧ M / D / D = L := by
  intro M L
  have h : M = D * (D * L) := by unfold M L; ring
  rw [h, Nat.mul_div_cancel_left _ hD, Nat.mul_div_cancel_left _ hD]
  exact ⟨dvd_mul_right _ _, rfl, dvd_mul_right _ _, rfl⟩

theorem exit_modulus_factor (q r : ℕ) (hℓ : 1 ≤ ℓ) :
    r * (q ^ 3 * r ^ (ℓ - 1)) = q ^ 2 * (q * r ^ ℓ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓ)
  rw [Nat.succ_sub_one, pow_succ r]
  ring

theorem exit_modulus_ratio (hq : 0 < q) (r : ℕ) (hℓ : 1 ≤ ℓ) :
    ((r : ℝ) / q ^ 2) * ((q ^ 3 * r ^ (ℓ - 1) : ℕ) : ℝ) =
      ((q * r ^ ℓ : ℕ) : ℝ) := by
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_comm _ ((q : ℝ) ^ 2)]
  exact_mod_cast exit_modulus_factor q r hℓ

/-- Exit takes the product from scale q² to scale r. The rounded coordinates
are centered modulo q r^ℓ. Each formula holds for every representative of
the input class. Odd r suffices, including the limiting case r = 1. -/
theorem output_modulus_and_scale {R ι : Type*} [CommRing R] [Finite ι] (b : Basis ι ℤ R)
    (hq : Odd q) (hr : Odd r) (hℓ : 1 ≤ ℓ) (hD : 0 < D) (hΔ : 0 < Δ) :
    let M := q ^ 3 * D ^ 2 * r ^ (ℓ - 1)
    let L := q ^ 3 * r ^ (ℓ - 1)
    let n := q * r ^ ℓ
    (D ∣ M ∧ M / D = D * L ∧ D ∣ M / D ∧ M / D / D = L) ∧
    Odd n ∧ ((r : ℝ) / q ^ 2) * L = n ∧
    Δ * ((q : ℝ) ^ 2 / Δ) = (q : ℝ) ^ 2 ∧
    ((r : ℝ) / q ^ 2) * (q : ℝ) ^ 2 = r ∧
    (∀ t : ℤ, |(r : ℝ) * t / q ^ 2 - roundTiesToEven ((r : ℝ) * t / q ^ 2)| < 1 / 2) ∧
    (∀ c : R, let y := scaledRoundLift b r (q ^ 2) L n (Ideal.Quotient.mk _ c)
      BasisCentered b n y ∧
        ∀ i, b.repr y i = centered n (roundTiesToEven ((r : ℝ) * b.repr c i / q ^ 2))) ∧
    (∀ c c' : R, (L : R) ∣ c - c' →
      basisCenter b n (projectRow b r (q ^ 2) c) =
        basisCenter b n (projectRow b r (q ^ 2) c')) := by
  intro M L n
  have hn : Odd n := hq.mul hr.pow
  have hq' := hq.pos
  have hp : Odd (q ^ 2) := hq.pow
  have he : r * L = q ^ 2 * n := exit_modulus_factor q r hℓ
  refine ⟨exit_modulus_divisions q r ℓ hD, hn, exit_modulus_ratio hq' r hℓ,
    mul_div_cancel₀ _ hΔ.ne', div_mul_cancel₀ _ (by positivity), ?_, ?_,
    fun _ _ h => basisCenter_projectRow_eq_of_dvd b hp he h⟩
  · intro t
    simpa only [Nat.cast_pow] using round_scaled_odd_lt hp r t
  · intro c y
    unfold y
    rw [scaledRoundLift_mk b hp he]
    refine ⟨basisCenter_bound b hn _, fun i => ?_⟩
    rw [repr_basisCenter, repr_projectRow, Nat.cast_pow]

/-- At r = q and a single retained level this is ordinary rescaling by q. -/
theorem ordinary_exit {R ι : Type*} [CommRing R] [Finite ι] (b : Basis ι ℤ R)
    (hq : Odd q) (c : R) :
    scaledRoundLift b q (q ^ 2) (q ^ 3 * q ^ (1 - 1)) (q * q ^ 1) (Ideal.Quotient.mk _ c) =
      basisCenter b (q ^ 2) (projectRow b 1 q c) := by
  rw [scaledRoundLift_mk b (hq.pow : Odd (q ^ 2)) (exit_modulus_factor q q (by decide : 1 ≤ 1)),
    pow_one, ← sq]
  congr 1
  apply b.ext_elem
  intro i
  rw [repr_projectRow, repr_projectRow, Nat.cast_pow, Nat.cast_one, one_mul]
  have hq' := hq.pos
  congr 1
  field_simp

end RSF

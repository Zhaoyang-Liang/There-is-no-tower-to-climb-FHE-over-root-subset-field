import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Proportional gains under finitely many nonnegative linear constraints -/

noncomputable section
namespace RSFBase

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

/-- Maximum load over all columns of the constraint matrix. -/
def gainLoad (A : Matrix ι κ ℝ) (u : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => ∑ i, A i j * u i)

/-- Normalize a strictly positive vector of arbitrary relative magnitudes. -/
def normalizeGains (A : Matrix ι κ ℝ) (ρ θ : ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  θ * u i / (ρ * gainLoad A u)

variable {A : Matrix ι κ ℝ} {u t r v : ι → ℝ} {ρ θ : ℝ}

theorem gainLoad_column_le (A : Matrix ι κ ℝ) (u : ι → ℝ) (j : κ) :
    ∑ i, A i j * u i ≤ gainLoad A u :=
  Finset.le_sup' (fun j => ∑ i, A i j * u i) (Finset.mem_univ j)

theorem gainLoad_le_iff (A : Matrix ι κ ℝ) (u : ι → ℝ) (b : ℝ) :
    gainLoad A u ≤ b ↔ ∀ j, ∑ i, A i j * u i ≤ b := by
  simp only [gainLoad, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

theorem gainLoad_pos (hA : ∀ i j, 0 ≤ A i j) (hA' : ∃ i j, 0 < A i j)
    (hu : ∀ i, 0 < u i) : 0 < gainLoad A u := by
  obtain ⟨i, j, hij⟩ := hA'
  exact lt_of_lt_of_le (Finset.sum_pos' (fun a _ => mul_nonneg (hA a j) (hu a).le)
    ⟨i, Finset.mem_univ _, mul_pos hij (hu i)⟩) (gainLoad_column_le A u j)

theorem gainLoad_mono (hA : ∀ i j, 0 ≤ A i j) (h : ∀ i, u i ≤ t i) :
    gainLoad A u ≤ gainLoad A t := by
  rw [gainLoad_le_iff]
  exact fun j => (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hA i j)).trans
    (gainLoad_column_le A t j)

theorem gainLoad_scale (A : Matrix ι κ ℝ) (u : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    gainLoad A (fun i => a * u i) = a * gainLoad A u := by
  have he (j) : ∑ i, A i j * (a * u i) = a * ∑ i, A i j * u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  apply le_antisymm
  · rw [gainLoad_le_iff]
    exact fun j => (he j).le.trans (mul_le_mul_of_nonneg_left (gainLoad_column_le A u j) ha)
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j => ∑ i, A i j * u i)
    change gainLoad A u = _ at hj
    rw [hj, ← he]
    exact gainLoad_column_le A _ j

/-- Normalization saturates the load constraint, irrespective of the
quality of any earlier optimization used to select the relative weights. -/
theorem normalizeGains_spec (hA : ∀ i j, 0 ≤ A i j) (hA' : ∃ i j, 0 < A i j)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hu : ∀ i, 0 < u i) :
    let t := normalizeGains A ρ θ u
    (∀ i, 0 < t i) ∧ ρ * gainLoad A t = θ ∧
      ∀ i, u i / t i = ρ * gainLoad A u / θ := by
  intro t
  have hH := gainLoad_pos hA hA' hu
  have he : t = fun i => θ / (ρ * gainLoad A u) * u i := by
    funext i
    dsimp only [t, normalizeGains]
    rw [div_mul_eq_mul_div]
  refine ⟨fun i => div_pos (mul_pos hθ (hu i)) (mul_pos hρ hH), ?_, fun i => ?_⟩
  · rw [he, gainLoad_scale A u (div_pos hθ (mul_pos hρ hH)).le]
    field_simp
  · have hi := hu i
    dsimp only [t, normalizeGains]
    field_simp

theorem normalizedRelativeGains_spec (hA : ∀ i j, 0 ≤ A i j) (hA' : ∃ i j, 0 < A i j)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hr : ∀ i, 0 < r i) (hv : ∀ i, 0 < v i) :
    let u := fun i => r i * v i
    let t := normalizeGains A ρ θ u
    (∀ i, 0 < t i) ∧ ρ * gainLoad A t = θ ∧
      ∀ i, r i / t i = (ρ * gainLoad A u / θ) / v i := by
  intro u t
  have hu (i) : 0 < u i := mul_pos (hr i) (hv i)
  obtain ⟨ht, he, hs⟩ := normalizeGains_spec hA hA' hρ hθ hu
  refine ⟨ht, he, fun i => ?_⟩
  rw [← hs i]
  change r i / t i = (r i * v i / t i) / v i
  rw [mul_div_right_comm, mul_div_cancel_right₀ _ (hv i).ne']

variable [Nonempty ι]

/-- Worst sensitivity over all coordinates. -/
def worstSensitivity (r t : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => r i / t i)

/-- Every feasible vector is at least as sensitive as the proportional one. -/
theorem proportionalGains_lower (hA : ∀ i j, 0 ≤ A i j)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i)
    (hb : ρ * gainLoad A t ≤ θ) :
    ρ * gainLoad A r / θ ≤ worstSensitivity r t := by
  let s := worstSensitivity r t
  have h (i) : r i / t i ≤ s := Finset.le_sup' (fun j => r j / t j) (Finset.mem_univ i)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hs : 0 < s := (div_pos (hr i) (ht i)).trans_le (h i)
  have hle : gainLoad A r ≤ s * gainLoad A t := by
    rw [← gainLoad_scale A t hs.le]
    exact gainLoad_mono hA fun j => (div_le_iff₀ (ht j)).mp (h j)
  rw [div_le_iff₀ hθ]
  calc
    _ ≤ ρ * (s * gainLoad A t) := mul_le_mul_of_nonneg_left hle hρ.le
    _ = s * (ρ * gainLoad A t) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hs.le

/-- The proportional gains are positive and feasible. They equalize every
coordinate sensitivity and attain the minimum worst sensitivity. -/
theorem proportionalGains_isLeast (hA : ∀ i j, 0 ≤ A i j) (hA' : ∃ i j, 0 < A i j)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hr : ∀ i, 0 < r i) :
    let H := gainLoad A r
    let t := fun i => θ * r i / (ρ * H)
    0 < H ∧ (∀ i, 0 < t i) ∧ ρ * gainLoad A t = θ ∧
      (∀ i, r i / t i = ρ * H / θ) ∧ worstSensitivity r t = ρ * H / θ ∧
      IsLeast {s : ℝ | ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
        ρ * gainLoad A w ≤ θ ∧ worstSensitivity r w = s} (ρ * H / θ) := by
  intro H t
  obtain ⟨ht, he, hs⟩ := normalizeGains_spec hA hA' hρ hθ hr
  have hw : worstSensitivity r t = ρ * H / θ := by
    have heq : (fun i => r i / t i) = fun _ => ρ * H / θ := funext hs
    rw [worstSensitivity, heq, Finset.sup'_const]
  refine ⟨gainLoad_pos hA hA' hr, ht, he, hs, hw, ⟨t, ht, he.le, hw⟩, ?_⟩
  rintro _ ⟨w, hpos, hb, rfl⟩
  exact proportionalGains_lower hA hρ hθ hr hpos hb

end RSFBase

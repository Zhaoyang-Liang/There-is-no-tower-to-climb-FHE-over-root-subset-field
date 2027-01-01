import Artifact.Article.Noise.GaussianEndpoints

/-! # Finite moment certificate, with a support argument beyond degree 34 -/

noncomputable section
namespace RSF.Rounded
open RSFBase
open scoped Nat

def left {α : Type*} [Zero α] (f : ℕ → α) (k : ℕ) : α :=
  if k = 0 then 0 else f (k-1)

def lowerDiff (k : ℕ) := lo k - left hi k
def upperDiff (k : ℕ) := hi k - left lo k

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

def raw (f : ℕ → ℕ) (r : ℕ) : ℕ := total (fun k => f k * k^(2*r)) 20

def vn : ℕ := 1032333259
def vd : ℕ := 100000000
def vLower : ℝ := (vn:ℝ)/vd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem certificate :
    0 < lo 19 ∧
    (∀ k : Fin 20, left hi k.val ≤ lo k.val) ∧
    vn * hi 19 < raw lowerDiff 1 * vd ∧
    raw upperDiff 1 * vd < (vn+1) * lo 19 ∧
    ∀ r : Fin 18, 2 ≤ r.val →
      raw upperDiff r.val * vd^r.val <
        (2*r.val-1)‼ * vn^r.val * lo 19 := by
  decide +kernel

theorem cum_pos : 0 < cum 19 :=
  pos_of_mul_pos_right
    (lt_of_lt_of_le (Nat.cast_pos.mpr certificate.1) (cum_bounds 19 (by decide)).1)
    scale_pos.le

def weight (k : Fin 20) : ℝ := (cum k.val - left cum k.val) / cum 19
def mag (k : Fin 20) : ℝ := k.val
def moment := evenMoment weight mag
def variance : ℝ := moment 1

theorem weight_bounds (i : Fin 20) :
    (lowerDiff i.val:ℝ) ≤ weight i * (scale * cum 19) ∧
    weight i * (scale * cum 19) ≤ upperDiff i.val := by
  have he : weight i * (scale * cum 19) =
      scale * cum i.val - scale * left cum i.val := by
    have hp := cum_pos
    rw [weight]
    field_simp
  have hl : (↑(left lo i.val):ℝ) ≤ scale * left cum i.val ∧
      (scale:ℝ) * left cum i.val ≤ ↑(left hi i.val) := by
    by_cases hi' : i.val = 0
    · simp [left, hi']
    · simpa only [left, ite_eq_right hi'] using cum_bounds (i.val-1) (by omega)
  have hc := cum_bounds i.val i.isLt
  have hu : left lo i.val ≤ hi i.val := by
    refine le_trans ?_ (le_trans (certificate.2.1 i) (Nat.le_succ _))
    unfold left hi
    split <;> omega
  rw [he, lowerDiff, upperDiff, Nat.cast_sub (certificate.2.1 i), Nat.cast_sub hu]
  exact ⟨sub_le_sub hc.1 hl.2, sub_le_sub hc.2 hl.1⟩

theorem weight_nonneg (i : Fin 20) : 0 ≤ weight i :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (weight_bounds i).1)
    (mul_pos scale_pos cum_pos)

theorem weight_sum : ∑ i, weight i = 1 := by
  have h (n : ℕ) : ∑ k ∈ Finset.range (n+1), (cum k - left cum k) = cum n := by
    induction n with
    | zero => simp [left]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [left]
  simp only [weight, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => cum k - left cum k), h 19, div_self cum_pos.ne']

theorem raw_cast (f : ℕ → ℕ) (n : ℕ) :
    (raw f n:ℝ) = ∑ i : Fin 20, (f i.val:ℝ) * mag i ^ (2*n) := by
  have he (g : ℕ → ℕ) (k : ℕ) : total g k = ∑ i ∈ Finset.range k, g i := by
    induction k with
    | zero => simp [total]
    | succ k ih => rw [total, ih, Finset.sum_range_succ]
  rw [raw, he]
  push_cast
  exact (Fin.sum_univ_eq_sum_range (fun k => (f k:ℝ) * (k:ℝ)^(2*n)) 20).symm

theorem moment_bounds (r : ℕ) :
    (raw lowerDiff r:ℝ) ≤ moment r * hi 19 ∧ moment r * lo 19 ≤ raw upperDiff r := by
  have hm : 0 ≤ moment r := by
    unfold moment evenMoment
    exact Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg i) (by unfold mag; positivity)
  have hc := cum_bounds 19 (by decide)
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left hc.2 hm),
    le_trans (mul_le_mul_of_nonneg_left hc.1 hm) ?_⟩
  · rw [raw_cast, moment, evenMoment, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_right_comm (weight i)]
    exact mul_le_mul_of_nonneg_right (weight_bounds i).1 (by unfold mag; positivity)
  · rw [raw_cast, moment, evenMoment, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_right_comm (weight i)]
    exact mul_le_mul_of_nonneg_right (weight_bounds i).2 (by unfold mag; positivity)

theorem variance_enclosure : 10.32333259 < variance ∧ variance < 10.32333260 := by
  have h₁ : (vn:ℝ) * hi 19 < raw lowerDiff 1 * (vd:ℝ) := by exact_mod_cast certificate.2.2.1
  have h₂ : (raw upperDiff 1:ℝ) * vd < ((vn:ℝ)+1) * lo 19 := by
    exact_mod_cast certificate.2.2.2.1
  have hp : 0 < (lo 19:ℝ) := Nat.cast_pos.mpr certificate.1
  have hq : 0 < (hi 19:ℝ) := by unfold hi; positivity
  have hv := moment_bounds 1
  norm_num only [vn, vd, Nat.cast_ofNat] at h₁ h₂
  unfold variance
  constructor
  · apply lt_of_mul_lt_mul_right _ hq.le
    rw [show (10.32333259 : ℝ) = 1032333259/100000000 by norm_num]
    linarith only [h₁, hv.1]
  · apply lt_of_mul_lt_mul_right _ hp.le
    rw [show (10.32333260 : ℝ) = 1032333260/100000000 by norm_num]
    linarith only [h₂, hv.2]

set_option maxRecDepth 4096 in
theorem small_moments (r : ℕ) (hr : 2 ≤ r) (hr' : r < 18) :
    moment r ≤ evenMajorant variance r := by
  have hc : (raw upperDiff r:ℝ) * (vd:ℝ)^r <
      ((2*r-1)‼ : ℝ) * (vn:ℝ)^r * lo 19 := by
    exact_mod_cast certificate.2.2.2.2 ⟨r,hr'⟩ hr
  have hp : 0 < (lo 19:ℝ) := Nat.cast_pos.mpr certificate.1
  have hd : 0 < (vd:ℝ) := by unfold vd; positivity
  have hv : (vn:ℝ)/vd ≤ variance := by
    unfold vn vd
    norm_num
    linarith [variance_enclosure.1]
  refine le_trans (b := evenMajorant ((vn:ℝ)/vd) r) ?_ ?_
  · apply le_of_mul_le_mul_right _ hp
    refine (moment_bounds r).2.trans ?_
    rw [evenMajorant, div_pow, ← mul_div_assoc, div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hd r)).mpr hc.le
  · unfold evenMajorant
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv _) (by positivity)

theorem all_moments (r : ℕ) : moment r ≤ evenMajorant variance r := by
  induction r with
  | zero => simp [moment, evenMoment, weight_sum, evenMajorant_zero]
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; rw [evenMajorant_one]; exact le_rfl
    by_cases hn : n+1 < 18
    · exact small_moments _ (by omega) hn
    have hv := variance_enclosure.1
    refine even_step weight_nonneg (fun i => ?_) (by linarith) ih
    have h₁ : (17:ℝ) ≤ n := by exact_mod_cast (show 17 ≤ n by omega)
    have h₂ : (i.val:ℝ) ≤ 19 := by exact_mod_cast (show i.val ≤ 19 by omega)
    have hv' : (35:ℝ)*variance ≤ (2*n+1:ℝ)*variance :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [mag]
    nlinarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem optimal : IsLeast {v : ℝ | ∀ t, symmetricMGF weight mag t ≤ Real.exp (v*t^2/2)}
    variance := least_proxy weight_nonneg weight_sum all_moments

end RSF.Rounded

import Artifact.Article.Complexity.OperationOnline
import Artifact.Article.Complexity.OperationStorage

/-! # Asymptotic online work, stored weights and workspace

The statements allow arbitrary families of admissible parameter choices.
Only k, the line-budget constants C, L, S and the fixed-circuit allowance A
are held fixed. The active prime and digit counts may grow independently.
-/

noncomputable section
namespace RSF.OperationCost
open RSFBase.GridProductCost Filter Asymptotics

variable {α : Type*} {l : Filter α} {k C L S : ℕ}

/-- The common cost scale R in the table. -/
def ringScale (r N : ℕ) : ℝ := (r : ℝ) * N * Real.logb 2 N

private theorem nat_isBigO {x y : α → ℕ} (B : ℕ) (h : ∀ᶠ t in l, x t ≤ B * y t) :
    (fun t => (x t : ℝ)) =O[l] (fun t => (y t : ℝ)) := by
  refine IsBigO.of_bound B (h.mono ?_)
  intro t ht
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast ht

private theorem real_time_bound {N B x m ℓ r K : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hs : 0 ≤ s) (hm : (m : ℝ) ≤ K * s)
    (hx : x ≤ B * (m * ℓ * (r * (N * Nat.clog 2 N)))) :
    (x : ℝ) ≤ (2 * B * K : ℝ) * (s * ℓ * ringScale r N) := by
  have hlog := clog_le_logb hN
  have hpos : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
  calc
    _ ≤ (B : ℝ) * ((m : ℝ) * ℓ * ((r : ℝ) * (N * (Nat.clog 2 N : ℝ)))) := by
      exact_mod_cast hx
    _ ≤ (B : ℝ) * (K * s * ℓ * ((r : ℝ) * (N * (2 * Real.logb 2 N)))) := by gcongr
    _ = _ := by unfold ringScale; ring

private theorem time_isBigO {N x m ℓ r : α → ℕ} {s : α → ℝ} (B K : ℕ)
    (h : ∀ᶠ t in l, 2 ≤ N t ∧ 0 ≤ s t ∧ (m t : ℝ) ≤ K * s t ∧
      x t ≤ B * (m t * ℓ t * (r t * (N t * Nat.clog 2 (N t))))) :
    (fun t => (x t : ℝ)) =O[l] (fun t => s t * ℓ t * ringScale (r t) (N t)) := by
  refine IsBigO.of_bound (2 * B * K : ℝ) (h.mono ?_)
  rintro t ⟨hN, hs, hm, hx⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (real_time_bound hN hs hm hx).trans
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity))

variable {p : α → Line} {m r ℓ N h : α → ℕ}

theorem ring_isBigO (A : ℕ) (H : ∀ᶠ t in l, Fits (p t) k (m t) C L S) :
    (fun t => ((r t * ringWork (p t) k (m t) A : ℕ) : ℝ)) =O[l]
      (fun t => ringScale (r t) ((m t).choose k)) := by
  refine IsBigO.of_bound (2 * ringFactor k C L A : ℝ) (H.mono ?_)
  intro t hp
  have hk := hp.hk
  have hm := hp.hm
  have hr := rank_ge (by omega : 1 ≤ k) hm
  have hN : 2 ≤ (m t).choose k := by omega
  have hx := Nat.mul_le_mul_left (r t) (ringWork_le (A := A) hp)
  rw [mul_left_comm] at hx
  have hb := real_time_bound (m := 1) (ℓ := 1) (K := 1) (s := 1) (r := r t)
    (x := r t * ringWork (p t) k (m t) A) (B := ringFactor k C L A) hN
    (by norm_num) (by norm_num) (by simpa only [one_mul, unitWork, logRank] using hx)
  simp only [Nat.cast_one, mul_one, one_mul] at hb
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity))

/-- The dense trace schedule needs room for two factors of degree at most
m−1 in its additional variable. This is a separate padding requirement. -/
theorem grid_isBigO (A : ℕ) (H : ∀ᶠ t in l, Fits (p t) k (m t) C L S ∧
    2 * m t - 1 ≤ (p t).n ∧ 0 < ℓ t) :
    ((fun t => (gridOnline (p t) k (m t) (r t) (ℓ t) A : ℝ)) =O[l]
      (fun t => rankRoot k (m t) * ℓ t * ringScale (r t) ((m t).choose k))) ∧
    ((fun t => (gridWeights k (m t) (r t) : ℝ)) =O[l]
      (fun t => ((r t * m t * (m t).choose k : ℕ) : ℝ))) ∧
    ((fun t => (gridSpace (p t) k (m t) (r t) (ℓ t) A : ℝ)) =O[l]
      (fun t => ((r t * (m t + ℓ t) * (m t).choose k : ℕ) : ℝ))) := by
  refine ⟨time_isBigO (m := m) (gridTimeFactor k C L A) k (H.mono ?_),
    nat_isBigO (8 * pairs k * (k + 1)) (H.mono ?_),
    nat_isBigO (gridSpaceFactor k C S A) (H.mono ?_)⟩
  · rintro t ⟨hp, _, hℓ⟩
    have hk := hp.hk
    have hm := hp.hm
    have hr := rank_ge (by omega : 1 ≤ k) hm
    exact ⟨by omega, rankRoot_nonneg _ _, le_mul_rankRoot (by omega) hm.le,
      gridOnline_le hp hℓ⟩
  · rintro t ⟨hp, _⟩
    exact gridWeights_le (by have := hp.hm; omega)
  · rintro t ⟨hp, _⟩
    exact gridSpace_le hp

theorem triples_isBigO (A : ℕ) (H : ∀ᶠ t in l, Fits (p t) 3 (m t) C L S ∧ 0 < ℓ t) :
    ((fun t => (tripleOnline (p t) (m t) (r t) (ℓ t) A : ℝ)) =O[l]
      (fun t => rankRoot 3 (m t) * ℓ t * ringScale (r t) ((m t).choose 3))) ∧
    ((fun t => (tripleWeights (p t) (m t) (r t) (ℓ t) A : ℝ)) =O[l]
      (fun t => ((r t * ℓ t * m t * (m t).choose 3 : ℕ) : ℝ))) ∧
    ((fun t => (tripleSpace (p t) (m t) (r t) (ℓ t) A : ℝ)) =O[l]
      (fun t => ((r t * ℓ t * (m t).choose 3 : ℕ) : ℝ))) := by
  refine ⟨time_isBigO (m := m) (tripleTimeFactor C L A) 3 (H.mono ?_),
    nat_isBigO (60 * gridFactor 3 C + 90 + A) (H.mono ?_),
    nat_isBigO (tripleSpaceFactor C S A) (H.mono ?_)⟩
  · rintro t ⟨hp, hℓ⟩
    have hm := hp.hm
    have hr := rank_ge (by decide : 1 ≤ 3) hm
    exact ⟨by omega, rankRoot_nonneg _ _, le_mul_rankRoot (by decide) hm.le,
      tripleOnline_le hp hℓ⟩
  · rintro t ⟨hp, hℓ⟩
    exact tripleWeights_le hp hℓ
  · rintro t ⟨hp, hℓ⟩
    exact tripleSpace_le hp hℓ

theorem fftStages_eq_logb {N h : ℕ} (he : N = 2 ^ (h + 1)) :
    (h : ℝ) = Real.logb 2 ((N : ℝ) / 2) := by
  rw [he, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_div_cancel_right₀ _ (by norm_num),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

theorem fft_isBigO (A : ℕ)
    (H : ∀ᶠ t in l, N t = 2 ^ (h t + 1) ∧ 0 < h t ∧ 0 < ℓ t) :
    ((fun t => (fftOnline (N t) (h t) (r t) (ℓ t) A : ℝ)) =O[l]
      (fun t => Real.logb 2 ((N t : ℝ) / 2) * ℓ t * ringScale (r t) (N t))) ∧
    ((fun t => (fftWeights (N t) (h t) (r t) : ℝ)) =O[l]
      (fun t => ((r t * h t * N t : ℕ) : ℝ))) ∧
    ((fun t => (fftSpace (N t) (r t) (ℓ t) A : ℝ)) =O[l]
      (fun t => ((r t * ℓ t * N t : ℕ) : ℝ))) := by
  refine ⟨time_isBigO (m := h) (fftTimeFactor A) 1 (H.mono ?_),
    nat_isBigO 6 (H.mono ?_), nat_isBigO (2 + A) (H.mono ?_)⟩
  · rintro t ⟨he, hh, hℓ⟩
    have hN : 2 ≤ N t := by
      rw [he, pow_succ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    rw [← fftStages_eq_logb he, Nat.cast_one, one_mul]
    exact ⟨hN, Nat.cast_nonneg _, le_rfl, fftOnline_le hh hℓ⟩
  · intro t _
    exact fftWeights_eq.le
  · rintro t ⟨_, _, hℓ⟩
    exact fftSpace_le hℓ

end RSF.OperationCost

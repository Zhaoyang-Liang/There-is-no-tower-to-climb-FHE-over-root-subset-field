import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Second moments of exchangeable zero-sum vectors on a finite sample space -/

namespace RSFBase
open scoped BigOperators

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S]

/-- An interchange of coordinates is realized by a permutation of the samples. -/
def SwapInvariant (X : S → I → ℝ) : Prop :=
  ∀ i j : I, ∃ e : Equiv.Perm S, ∀ s k, X (e s) k = X s (Equiv.swap i j k)

variable {X : S → I → ℝ}

omit [Fintype I] [Nonempty S] in
private theorem SwapInvariant.expect_eq (hs : SwapInvariant X) (f : ℝ → ℝ) (i j : I) :
    (𝔼 s, f (X s i)) = 𝔼 s, f (X s j) := by
  obtain ⟨e, he⟩ := hs i j
  exact Fintype.expect_equiv e _ _ (fun s => by rw [he, Equiv.swap_apply_right])

omit [Nonempty S] in
theorem SwapInvariant.mean (hs : SwapInvariant X) (hz : ∀ s, ∑ i, X s i = 0) (i : I) :
    (𝔼 s, X s i) = 0 := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have h : (∑ j, 𝔼 s, X s j) = ∑ _j : I, 𝔼 s, X s i :=
    Finset.sum_congr rfl fun j _ => hs.expect_eq id j i
  rw [← Finset.expect_sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  simp only [hz, Finset.expect_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

theorem SwapInvariant.second (hs : SwapInvariant X) (hz : ∀ s, ∑ i, X s i = 0)
    {H : ℝ} (he : ∀ s, ∑ i, X s i ^ 2 = H) (hn : 1 < Fintype.card I) (i j : I) :
    (𝔼 s, X s i * X s j) =
      H / (Fintype.card I - 1) * ((if i = j then 1 else 0) - 1 / Fintype.card I) := by
  have hn' : (1:ℝ) < Fintype.card I := by exact_mod_cast hn
  have hn₀ : (Fintype.card I:ℝ) ≠ 0 := by linarith
  have hn₁ : (Fintype.card I:ℝ) - 1 ≠ 0 := by linarith
  have hd : (𝔼 s, X s i * X s i) = H / Fintype.card I := by
    have h : (∑ k, 𝔼 s, X s k ^ 2) = ∑ _k : I, 𝔼 s, X s i ^ 2 :=
      Finset.sum_congr rfl fun k _ => hs.expect_eq (fun x => x ^ 2) k i
    rw [← Finset.expect_sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    simp only [he, Fintype.expect_const] at h
    rw [eq_div_iff hn₀, mul_comm]
    simpa only [sq] using h.symm
  by_cases hij : i = j
  · subst j
    rw [hd, ite_eq_left rfl]
    field_simp
  let v := 𝔼 s, X s i * X s j
  have hsum : ∑ k, (𝔼 s, X s i * X s k) = 0 := by
    rw [← Finset.expect_sum_comm]
    simp only [← Finset.mul_sum, hz, mul_zero, Finset.expect_const_zero]
  have hk (k : I) : (𝔼 s, X s i * X s k) =
      v + if k = i then H / Fintype.card I - v else 0 := by
    by_cases hki : k = i
    · subst k; rw [hd, ite_eq_left rfl, add_sub_cancel]
    rw [ite_eq_right hki, add_zero]
    obtain ⟨e, h⟩ := hs k j
    exact Fintype.expect_equiv e _ _ fun s => by
      rw [h, h, Equiv.swap_apply_of_ne_of_ne (Ne.symm hki) hij, Equiv.swap_apply_right]
  simp_rw [hk] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hsum
  rw [ite_eq_right hij]
  change v = _
  have heq : v * ((Fintype.card I:ℝ) - 1) = -(H / Fintype.card I) := by linarith
  rw [← eq_div_iff hn₁] at heq
  rw [heq]
  ring

theorem SwapInvariant.linear_second (hs : SwapInvariant X) (hz : ∀ s, ∑ i, X s i = 0)
    {H : ℝ} (he : ∀ s, ∑ i, X s i ^ 2 = H) (hn : 1 < Fintype.card I) (a : I → ℝ) :
    (𝔼 s, (∑ i, a i * X s i) ^ 2) = H / (Fintype.card I - 1) *
      ((∑ i, a i ^ 2) - (∑ i, a i) ^ 2 / Fintype.card I) := by
  have hex (s : S) : (∑ i, a i * X s i) ^ 2 =
      ∑ i, ∑ j, (a i * a j) * (X s i * X s j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hex, Finset.expect_sum_comm, ← Finset.mul_expect, hs.second hz he hn]
  let c := H / (Fintype.card I - 1 : ℝ)
  let N : ℝ := Fintype.card I
  have hterm (i j : I) : a i * a j * (c * ((if i = j then 1 else 0) - 1 / N)) =
      c * (if i = j then a i ^ 2 else 0) - c * a i * a j / N := by
    by_cases hij : i = j
    · subst j; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
    · rw [ite_eq_right hij, ite_eq_right hij]; ring
  change (∑ i, ∑ j, a i * a j * (c * ((if i = j then 1 else 0) - 1 / N))) = _
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  simp [← Finset.sum_mul, ← Finset.mul_sum, c, N]
  ring

end RSFBase

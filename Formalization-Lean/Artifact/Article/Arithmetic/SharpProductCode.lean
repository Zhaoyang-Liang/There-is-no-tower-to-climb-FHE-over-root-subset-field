import Artifact.Support.LinearAlgebra.SymmetricExpansion
import Mathlib.Data.Fintype.Perm

/-! # Separated exponent intervals for the sharp product bound -/

noncomputable section
namespace RSF.SharpProduct

open RSFBase Set

variable {k m : ℕ}

/-- With zero-based indices this is 3k − 1 + 2ks. -/
def source (s : Fin k) : ℕ := 3*k - 1 + 2*k*s.val

def target (r : Fin k) : ℕ := 2*r.val + 1

def offset (r : Fin k) (e : Bool) : ℕ := 2*r.val + if e then 0 else 1

theorem offset_lt (r : Fin k) (e : Bool) : offset r e < 2*k := by
  unfold offset
  split <;> omega

theorem target_lt_source (r s : Fin k) : target r < source s := by
  unfold target source
  omega

theorem source_gap {s s' : Fin k} (hs : s < s') : source s + 2*k ≤ source s' := by
  have he : s.val + 1 ≤ s'.val := hs
  unfold source
  have hb := Nat.mul_le_mul_left (2*k) he
  rw [Nat.mul_add, Nat.mul_one] at hb
  omega

theorem source_strictMono : StrictMono (source (k := k)) := by
  intro s s' h
  have := source_gap h
  omega

theorem target_strictMono : StrictMono (target (k := k)) := by
  intro r r' h
  unfold target
  omega

variable (hm : 2 * k^2 + k ≤ m)

include hm in
theorem source_lt (s : Fin k) : source s < m := by
  have hb := Nat.mul_le_mul_left (2*k) (show s.val + 1 ≤ k from s.isLt)
  rw [Nat.mul_add, Nat.mul_one] at hb
  unfold source
  rw [show 2*k*k = 2*k^2 by ring] at hb
  have hk := Fin.pos s
  omega

include hm in
theorem target_lt (r : Fin k) : target r < m :=
  (target_lt_source r r).trans (source_lt hm r)

/-- The determinant and output column labels. -/
def sourceLabel : powersetCard (Fin m) k :=
  powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono
    (fun i => ⟨source i, source_lt hm i⟩) (fun _ _ h => source_strictMono h))

def targetLabel : powersetCard (Fin m) k :=
  powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono
    (fun i => ⟨target i, target_lt hm i⟩) (fun _ _ h => target_strictMono h))

@[simp] theorem sourceLabel_apply (s : Fin k) :
    (powersetCard.ofFinEmbEquiv.symm (sourceLabel hm) s).val = source s := by
  rw [sourceLabel, Equiv.symm_apply_apply]
  rfl

@[simp] theorem targetLabel_apply (r : Fin k) :
    (powersetCard.ofFinEmbEquiv.symm (targetLabel hm) r).val = target r := by
  rw [targetLabel, Equiv.symm_apply_apply]
  rfl

/-- One bounded exponent encodes the interval, the position and the choice of summand. -/
def code (s r : Fin k) (e : Bool) : Fin (m-k+1) :=
  ⟨m - source s + offset r e, by
    have := source_lt hm s
    have h := offset_lt r e
    unfold source at *
    omega⟩

theorem source_add_code (s r : Fin k) (e : Bool) :
    source s + (code hm s r e).val = m + offset r e := by
  have := source_lt hm s
  unfold code
  dsimp
  omega

theorem code_injective {s r s' r' : Fin k} {e e' : Bool}
    (he : code hm s r e = code hm s' r' e') : s = s' ∧ r = r' ∧ e = e' := by
  have h₁ := source_add_code hm s r e
  have h₂ := source_add_code hm s' r' e'
  rw [he] at h₁
  have hl := offset_lt r e
  have hl' := offset_lt r' e'
  have hs : s = s' := by
    rcases lt_trichotomy s s' with h | h | h
    · have := source_gap h
      omega
    · exact h
    · have := source_gap h
      omega
  subst s'
  have he' : offset r e = offset r' e' := by omega
  refine ⟨rfl, ?_⟩
  cases e <;> cases e' <;> simp [offset] at he' ⊢ <;> omega

abbrev Choices (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool)

def word (p : Choices k) (r : Fin k) : Fin (m-k+1) := code hm (p.1 r) r (p.2 r)

/-- Sorting retains all the information carried by the disjoint intervals. -/
def sortedWord (p : Choices k) : RectTuple k m :=
  ⟨word hm p ∘ Tuple.sort (word hm p), Tuple.monotone_sort _⟩

theorem word_mem_orbit (p : Choices k) :
    (fun i => (word hm p i).val) ∈ exponentOrbit (fun i => (sortedWord hm p i).val) := by
  refine mem_exponentOrbit.mpr ⟨(Tuple.sort (word hm p)).symm, ?_⟩
  ext i
  simp [sortedWord]

theorem sortedWord_injective : Function.Injective (sortedWord hm) := by
  intro p q hpq
  obtain ⟨σ, hσ⟩ := mem_exponentOrbit.mp (word_mem_orbit hm p)
  obtain ⟨τ, hτ⟩ := mem_exponentOrbit.mp (word_mem_orbit hm q)
  rw [hpq] at hσ
  have he (r : Fin k) : p.1 r = q.1 r ∧ p.2 r = q.2 r := by
    have ha : word hm p r = word hm q (τ.symm (σ r)) := by
      apply Fin.ext
      exact (congrFun hσ r).trans ((by
        simpa [Function.comp_apply] using (congrFun hτ (τ.symm (σ r))).symm) :
        (sortedWord hm q (σ r)).val = (word hm q (τ.symm (σ r))).val)
    have h1 := code_injective hm ha
    rw [← h1.2.1] at h1
    exact ⟨h1.1, h1.2.2⟩
  exact Prod.ext (Equiv.ext fun i => (he i).1) (funext fun i => (he i).2)

theorem word_bits_injective (σ : Equiv.Perm (Fin k)) :
    Function.Injective (fun e : Fin k → Bool => word hm (σ, e)) := by
  intro e f he
  exact funext fun i => (code_injective hm (congrFun he i)).2.2

/-- The lift by one has coefficient 1. The other summand has coefficient −2. -/
def weight (e : Bool) : ℤ := if e then 1 else -2

def bitSign (e : Bool) : ℤ := if e then 1 else -1

def chosenSign (p : Choices k) : ℤ :=
  (Equiv.Perm.sign p.1 : ℤ) * ∏ i, bitSign (p.2 i)

theorem abs_chosenSign (p : Choices k) : |chosenSign p| = 1 := by
  have hb (e) : |bitSign e| = 1 := by cases e <;> simp [bitSign]
  rw [chosenSign, abs_mul, Finset.abs_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p.1) with h | h <;> simp [h, hb]

/-- The chosen signs make the two reductions add with absolute weights 1 and 2. -/
theorem sum_chosenSign_weight (σ : Equiv.Perm (Fin k)) :
    ∑ e : Fin k → Bool,
      ((Equiv.Perm.sign σ : ℤ) * chosenSign (σ, e)) * ∏ i, weight (e i) = 3 ^ k := by
  have hs : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    _ = ∑ e : Fin k → Bool, ∏ i, bitSign (e i) * weight (e i) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [chosenSign, ← mul_assoc, hs, one_mul, Finset.prod_mul_distrib]
    _ = ∏ _i : Fin k, ∑ b : Bool, bitSign b * weight b := by rw [Fintype.prod_sum]
    _ = _ := by norm_num [Fintype.sum_bool, bitSign, weight]

variable (h : k ≤ m)

/-- Label assigned to a permutation and a choice of reductions. -/
def label (p : Choices k) := tupleSubsetEquiv h (sortedWord hm p)

theorem label_injective : Function.Injective (label hm h) :=
  (tupleSubsetEquiv h).injective.comp (sortedWord_injective hm)

/-- Assign the chosen signs on the coded labels and zero elsewhere. -/
def input (J : powersetCard (Fin m) k) : ℤ :=
  Function.extend (label hm h) chosenSign (fun _ => 0) J

theorem input_label (p : Choices k) : input hm h (label hm h p) = chosenSign p :=
  (label_injective hm h).extend_apply _ _ p

theorem abs_input_le (J : powersetCard (Fin m) k) : |input hm h J| ≤ 1 := by
  by_cases hJ : ∃ p, label hm h p = J
  · obtain ⟨p, rfl⟩ := hJ
    rw [input_label, abs_chosenSign]
  · rw [input, Function.extend_apply' _ _ _ hJ]
    norm_num

theorem exists_abs_input_eq : ∃ J, |input hm h J| = 1 := by
  refine ⟨label hm h (1, fun _ => false), ?_⟩
  rw [input_label, abs_chosenSign]

end RSF.SharpProduct

import Artifact.Support.Analysis.Fischer
import Artifact.Support.LinearAlgebra.SymmetricExpansion
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Perm

/-! # Generating polynomial for the monomial symmetric row

The occupancy vector records which variable was selected from each factor.
Its fibers are exactly the permutation orbits, including repeated indices.
-/

noncomputable section
namespace RSFBase.Fischer

open MvPolynomial

variable {ι κ : Type*} [Fintype κ]

/-- Exponents obtained by choosing variable a(i) from factor i. -/
def occupancy (a : κ → ι) : ι →₀ ℕ := ∑ i, Finsupp.single (a i) 1

theorem occupancy_apply (a : κ → ι) (j : ι) [DecidableEq ι] :
    occupancy a j = Fintype.card {i // a i = j} := by
  simp only [occupancy, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Fintype.card_subtype, Finset.card_filter]

/-- Equality of occupancies is precisely equality up to permutation. -/
theorem occupancy_eq_iff (a b : κ → ι) :
    occupancy a = occupancy b ↔ ∃ σ : Equiv.Perm κ, a = b ∘ σ := by
  classical
  constructor
  · intro he
    let e (j : ι) : {i // a i = j} ≃ {i // b i = j} :=
      Fintype.equivOfCardEq (by rw [← occupancy_apply a j, ← occupancy_apply b j, he])
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨σ, rfl⟩
    exact Equiv.sum_comp σ (fun i => Finsupp.single (b i) 1)

variable [Fintype ι]

theorem sum_occupancy (a : κ → ι) : ∑ j, occupancy a j = Fintype.card κ := by
  classical
  simp only [occupancy, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_comm]
  simp

theorem weight_occupancy_le (a : κ → ι) : weight (occupancy a) ≤ (Fintype.card κ).factorial := by
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  rw [← sum_occupancy a]
  exact Nat.prod_factorial_dvd_factorial_sum _ _

/-- Product expansion, with no assumption on vanishing or repeated coefficients. -/
theorem coeff_prod_linearForm [DecidableEq κ] [DecidableEq ι] (v : κ → ι → ℂ) (d : ι →₀ ℕ) :
    coeff d (∏ i, linearForm (v i)) =
      ∑ a : κ → ι with occupancy a = d, ∏ i, v i (a i) := by
  rw [Finset.sum_filter]
  simp only [linearForm, Fintype.prod_sum, C_mul_X_eq_monomial, ← monomial_sum_prod,
    coeff_sum, coeff_monomial, occupancy]
  rfl

variable {k m : ℕ}

/-- Generating polynomial whose coefficients form the monomial row. -/
def generatingPolynomial (m : ℕ) (x : Fin k → ℂ) : MvPolynomial (Fin (m-k+1)) ℂ :=
  ∏ i, linearForm (fun j => x i ^ j.val)

/-- Repeated entries of the indexing tuple do not cause multiplicities. -/
theorem coeff_generatingPolynomial (x : Fin k → ℂ) (a : RectTuple k m) :
    coeff (occupancy a) (generatingPolynomial m x) =
      monomialSymmValue (fun i => (a i).val) x := by
  rw [generatingPolynomial, coeff_prod_linearForm, monomialSymmValue]
  refine Finset.sum_bij (fun b _ i => (b i).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    obtain ⟨σ, rfl⟩ := (occupancy_eq_iff _ _).mp (Finset.mem_filter.mp hb).2
    exact mem_exponentOrbit.mpr ⟨σ, rfl⟩
  · intro b _ c _ h
    exact funext fun i => Fin.ext (congrFun h i)
  · intro b hb
    obtain ⟨σ, rfl⟩ := mem_exponentOrbit.mp hb
    exact ⟨a ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (occupancy_eq_iff _ _).mpr ⟨σ, rfl⟩⟩, rfl⟩

/-- The sorted tuple is recovered uniquely from its exponent vector. -/
theorem occupancy_rectTuple_injective :
    Function.Injective (fun a : RectTuple k m => occupancy a) := by
  intro a b h
  obtain ⟨σ, he⟩ := (occupancy_eq_iff _ _).mp h
  apply rectTuple_eq_of_mem_exponentOrbit (self_mem_exponentOrbit _)
  exact mem_exponentOrbit.mpr ⟨σ, funext fun i => congrArg Fin.val (congrFun he i)⟩

/-- Every nonzero coefficient is accounted for by a rectangular tuple. -/
theorem support_generatingPolynomial [Fintype (RectTuple k m)] (x : Fin k → ℂ) :
    (generatingPolynomial m x).support ⊆
      Finset.univ.image (fun a : RectTuple k m => occupancy a) := by
  intro d hd
  rw [mem_support_iff, generatingPolynomial, coeff_prod_linearForm] at hd
  obtain ⟨b, hb, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  let a : RectTuple k m := ⟨b ∘ Tuple.sort b, Tuple.monotone_sort b⟩
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
    ((occupancy_eq_iff _ _).mpr ⟨Tuple.sort b, rfl⟩).trans (Finset.mem_filter.mp hb).2⟩


/-- The Fischer norm of the generating polynomial is exactly the weighted
sum of squared monomial symmetric values. -/
theorem normSq_generatingPolynomial [Fintype (RectTuple k m)] (x : Fin k → ℂ) :
    normSq (generatingPolynomial m x) =
      ∑ a : RectTuple k m, ‖monomialSymmValue (fun i => (a i).val) x‖ ^ 2 *
        (weight (occupancy a) : ℝ) := by
  classical
  rw [normSq, Finset.sum_subset (support_generatingPolynomial x) ?_,
    Finset.sum_image occupancy_rectTuple_injective.injOn]
  · simp only [coeff_generatingPolynomial]
  · intro d _ hd
    simp [show coeff d (generatingPolynomial m x) = 0 by simpa [mem_support_iff] using hd]

theorem normSq_generatingPolynomial_le [Fintype (RectTuple k m)] (x : Fin k → ℂ) :
    normSq (generatingPolynomial m x) ≤ (k.factorial : ℝ) *
      ∑ a : RectTuple k m, ‖monomialSymmValue (fun i => (a i).val) x‖ ^ 2 := by
  rw [normSq_generatingPolynomial, mul_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact_mod_cast (show weight (occupancy a) ≤ k.factorial by
    simpa only [Fintype.card_fin] using weight_occupancy_le (κ := Fin k) a)

/-- The lower bound uses only lower bounds on the moduli of the inputs.
In particular neither separation nor distinctness is required. -/
theorem le_normSq_generatingPolynomial (m : ℕ) (x : Fin k → ℂ) (hx : ∀ i, 1 ≤ ‖x i‖) :
    ((m - k + 1 : ℕ) : ℝ) ^ k ≤ normSq (generatingPolynomial m x) := by
  refine le_trans ?_ (prod_le_normSq_prod_linearForm Finset.univ
    (fun i (a : Fin (m-k+1)) => x i ^ a.val))
  have h (i : Fin k) : ((m-k+1 : ℕ) : ℝ) ≤ ∑ a : Fin (m-k+1), ‖x i ^ a.val‖ ^ 2 := by
    calc
      _ = ∑ _ : Fin (m-k+1), (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
        rw [norm_pow]
        exact one_le_pow₀ (one_le_pow₀ (hx i))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod (s := Finset.univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (m-k+1))
      (fun i _ => h i)

end RSFBase.Fischer

namespace RSFBase

variable {k m : ℕ}

/-- A row of monomial symmetric values has squared norm at least N/k!
for N = m.choose k. -/
theorem monomial_row_lower [Fintype (RectTuple k m)] (h : k ≤ m) (x : Fin k → ℂ)
    (hx : ∀ i, 1 ≤ ‖x i‖) :
    (m.choose k : ℝ) ≤ (k.factorial : ℝ) *
      ∑ a : RectTuple k m, ‖monomialSymmValue (fun i => (a i).val) x‖ ^ 2 := by
  refine le_trans ?_ ((Fischer.le_normSq_generatingPolynomial m x hx).trans
    (Fischer.normSq_generatingPolynomial_le x))
  have hn : m.choose k ≤ (m-k+1)^k := by
    rw [show m-k+1 = m+1-k by omega]
    exact Nat.choose_le_sub_pow m k
  exact_mod_cast hn

/-- One orbit contains at most k! distinct exponent tuples. -/
theorem card_exponentOrbit_le (a : Fin k → ℕ) : (exponentOrbit a).card ≤ k.factorial := by
  apply Finset.card_image_le.trans
  simp [Fintype.card_perm]

/-- Uniform bound for one monomial symmetric function from a bound on the powers. -/
theorem norm_monomialSymmValue_le (a : RectTuple k m) (x : Fin k → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i (j : Fin (m-k+1)), ‖x i‖ ^ j.val ≤ B) :
    ‖monomialSymmValue (fun i => (a i).val) x‖ ≤ (k.factorial : ℝ) * B ^ k := by
  let b := fun i => (a i).val
  rw [monomialSymmValue]
  refine (norm_sum_le _ _).trans ?_
  have hu (d : Fin k → ℕ) (hd : d ∈ exponentOrbit b) : ‖∏ i, x i ^ d i‖ ≤ B ^ k := by
    obtain ⟨σ, rfl⟩ := mem_exponentOrbit.mp hd
    rw [norm_prod]
    have he (i : Fin k) : ‖x i ^ (b ∘ σ) i‖ ≤ B := by
      rw [norm_pow]
      exact hx i (a (σ i))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg (x i ^ (b ∘ σ) i))
        (fun i _ => he i)
  have hs := Finset.sum_le_card_nsmul _ _ _ hu
  rw [nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_exponentOrbit_le b))
    (pow_nonneg hB _))

/-- A uniform bound B on the input powers gives an upper bound on the
squared row norm. -/
theorem monomial_row_upper [Fintype (RectTuple k m)] (h : k ≤ m) (x : Fin k → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hx : ∀ i (j : Fin (m-k+1)), ‖x i‖ ^ j.val ≤ B) :
    (∑ a : RectTuple k m, ‖monomialSymmValue (fun i => (a i).val) x‖ ^ 2) ≤
      (m.choose k : ℝ) * ((k.factorial : ℝ) * B ^ k) ^ 2 := by
  have hc : Fintype.card (RectTuple k m) = m.choose k := by
    rw [← Nat.card_eq_fintype_card, card_rectTuple h]
  have hu (a : RectTuple k m) (_ : a ∈ Finset.univ) :
      ‖monomialSymmValue (fun i => (a i).val) x‖ ^ 2 ≤ ((k.factorial : ℝ) * B ^ k) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_monomialSymmValue_le a x hB hx) _
  simpa only [Finset.card_univ, hc, nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hu

end RSFBase

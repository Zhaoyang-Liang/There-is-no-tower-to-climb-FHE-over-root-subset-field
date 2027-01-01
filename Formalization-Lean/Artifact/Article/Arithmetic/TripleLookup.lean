import Artifact.Support.Analysis.MonomialCoeff
import Artifact.Support.Analysis.AlternantCoeff
import Mathlib.Order.PiLex

/-! # Zero extension and sorting of integer triples -/

noncomputable section
namespace RSF

open RSFBase MvPolynomial Set
variable {m : ℕ}

namespace Triple

/-- An exponent vector with three nonnegative entries. -/
def exp (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]

@[simp] theorem exp_zero (a b c : ℕ) : exp a b c 0 = a := rfl
@[simp] theorem exp_one (a b c : ℕ) : exp a b c 1 = b := rfl
@[simp] theorem exp_two (a b c : ℕ) : exp a b c 2 = c := rfl

/-- Ordinary coefficient extraction, set to zero at any negative index. -/
def signedCoeff (P : MvPolynomial (Fin 3) ℤ) (a b c : ℤ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c then coeff (exp a.toNat b.toNat c.toNat) P else 0

theorem coeff_shift (P : MvPolynomial (Fin 3) ℤ) (a b c r s t : ℕ) :
    coeff (exp a b c) (monomial (exp r s t) 1 * P) =
      signedCoeff P (a - r : ℤ) (b - s : ℤ) (c - t : ℤ) := by
  have hl : exp r s t ≤ exp a b c ↔ r ≤ a ∧ s ≤ b ∧ t ≤ c := by
    constructor
    · intro he
      exact ⟨he 0, he 1, he 2⟩
    · rintro ⟨hr, hs, ht⟩ i
      fin_cases i <;> assumption
  have he : exp a b c - exp r s t =
      exp (a - r : ℤ).toNat (b - s : ℤ).toNat (c - t : ℤ).toNat := by
    ext i
    rw [Finsupp.tsub_apply]
    fin_cases i <;> simp
  simp only [coeff_monomial_mul', hl, he, one_mul, signedCoeff]
  split_ifs <;> first | rfl | omega

/-- A coordinate lies inside the rectangular exponent box. -/
abbrev Valid (m : ℕ) (a b c : ℤ) : Prop :=
  0 ≤ a ∧ a ≤ ↑(m-3 : ℕ) ∧ 0 ≤ b ∧ b ≤ ↑(m-3 : ℕ) ∧ 0 ≤ c ∧ c ≤ ↑(m-3 : ℕ)

def sorted (a b c : ℤ) : Fin 3 → ℤ := ![a,b,c] ∘ Tuple.sort ![a,b,c]

theorem sorted_monotone (a b c : ℤ) : Monotone (sorted a b c) := Tuple.monotone_sort _

theorem sorted_eq {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    sorted a b c = ![a,b,c] := by
  have h : Monotone ![a,b,c] := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact hab
    · exact hbc
  rw [sorted, Tuple.sort_eq_refl_iff_monotone.mpr h]
  rfl

theorem sorted_bounds {a b c : ℤ} (hb : Valid m a b c) (i : Fin 3) :
    0 ≤ sorted a b c i ∧ sorted a b c i ≤ ↑(m-3 : ℕ) := by
  have ha (j : Fin 3) : 0 ≤ ![a,b,c] j ∧ ![a,b,c] j ≤ ↑(m-3 : ℕ) := by
    unfold Valid at hb
    fin_cases j <;> simp <;> omega
  exact ha (Tuple.sort ![a,b,c] i)

def rect {a b c : ℤ} (hb : Valid m a b c) : RectTuple 3 m where
  toFun i := ⟨(sorted a b c i).toNat, by have := sorted_bounds hb i; omega⟩
  monotone' := fun _ _ h => Int.toNat_le_toNat (sorted_monotone _ _ _ h)

theorem rect_mem_orbit {a b c : ℤ} (hb : Valid m a b c) :
    (exp a.toNat b.toNat c.toNat : Fin 3 → ℕ) ∈
      exponentOrbit (fun i => (rect hb i).val) := by
  refine mem_exponentOrbit.mpr ⟨(Tuple.sort ![a,b,c]).symm, ?_⟩
  funext i
  change exp a.toNat b.toNat c.toNat i =
    (![a,b,c] (Tuple.sort ![a,b,c] ((Tuple.sort ![a,b,c]).symm i))).toNat
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

end Triple
open Triple

/-- Lookup in the symmetric coefficient array, retaining signed integer indices. -/
def tripleEntry (h : 3 ≤ m) (u : powersetCard (Fin m) 3 → ℤ) (a b c : ℤ) : ℤ :=
  signedCoeff (monomialCombination h u) a b c

variable (h : 3 ≤ m) (u : powersetCard (Fin m) 3 → ℤ) {a b c : ℤ}

/-- A valid lookup reads the entry indexed by the sorted tuple. -/
theorem tripleEntry_valid (hb : Valid m a b c) :
    tripleEntry h u a b c = u (tupleSubsetEquiv h (rect hb)) := by
  rw [tripleEntry, signedCoeff, ite_eq_left ⟨hb.1, hb.2.2.1, hb.2.2.2.2.1⟩]
  apply coeff_monomialCombination
  rw [Equiv.symm_apply_apply]
  exact rect_mem_orbit hb

/-- Negative and oversized coordinates both produce zero. -/
theorem tripleEntry_invalid (hb : ¬Valid m a b c) : tripleEntry h u a b c = 0 := by
  rw [tripleEntry, signedCoeff]
  split
  · by_contra hn
    have hl (i) := (monomial_le_degreeOf i (mem_support_iff.mpr hn)).trans
      (degreeOf_monomialCombination_le h u i)
    have h0 := hl 0
    have h1 := hl 1
    have h2 := hl 2
    simp only [exp_zero, exp_one, exp_two] at h0 h1 h2
    unfold Valid at hb
    omega
  · rfl

theorem tripleEntry_sorted_eq {x y z : ℤ} (hb : Valid m a b c) (hd : Valid m x y z)
    (he : sorted a b c = sorted x y z) :
    tripleEntry h u a b c = tripleEntry h u x y z := by
  have hr : rect hb = rect hd := by
    apply OrderHom.ext
    funext i
    exact Fin.ext (congrArg Int.toNat (congrFun he i))
  rw [tripleEntry_valid h u hb, tripleEntry_valid h u hd, hr]

/-- At an increasing target, the corresponding alternant coefficient has positive sign. -/
theorem tripleEntry_alternant (hb : Valid m a b c) (hab : a ≤ b) (hbc : b ≤ c) :
    coeff (exp a.toNat (b.toNat + 1) (c.toNat + 2)) (alternantCombination h u) =
      tripleEntry h u a b c := by
  rw [tripleEntry_valid h u hb, ← coeff_alternantCombination_sorted h u (tupleSubsetEquiv h (rect hb))]
  have he : alternantExponent (tupleSubsetEquiv h (rect hb)) 1 =
      exp a.toNat (b.toNat + 1) (c.toNat + 2) := by
    ext i
    rw [alternantExponent_apply, Equiv.Perm.one_apply, tupleSubsetEquiv_column]
    change (sorted a b c i).toNat + i.val = _
    rw [sorted_eq hab hbc]
    fin_cases i <;> rfl
  rw [he]

end RSF

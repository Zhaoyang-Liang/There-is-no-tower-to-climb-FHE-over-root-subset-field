import Mathlib.Algebra.Squarefree.Basic
import Artifact.Article.Fields.Trinomial
import Artifact.Support.Polynomial.RootCollisions
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FieldSimp

/-! # Discriminant and repeated roots of the even-degree trinomial -/

noncomputable section
namespace RSF
open Polynomial

variable {m : ℕ}

/-- The quantity D_m in the paper, before applying the discriminant sign. -/
def trinomialDiscFactor (m : ℕ) : ℤ := 2 ^ (m - 1) * (m : ℤ) ^ m - ((m : ℤ) - 1) ^ (m - 1)

/-- The factor D_m is positive for every m at least two. -/
theorem trinomialDiscFactor_pos (hm : 2 ≤ m) : 0 < trinomialDiscFactor m := by
  apply sub_pos.mpr
  have hm1 : (1 : ℤ) < m := by omega
  refine lt_of_le_of_lt (pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ m - 1)
    (by omega : (m : ℤ) - 1 ≤ m) (m - 1)) ?_
  exact (pow_lt_pow_right₀ hm1 (by omega : m - 1 < m)).trans_le
    (le_mul_of_one_le_left (pow_nonneg (by omega) _) (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)))

/-- D_m has no prime factor in common with 2m(m-1). -/
theorem trinomialDiscFactor_coprime (hm : 2 ≤ m) (he : Even m) :
    IsCoprime (trinomialDiscFactor m) (2 * (m : ℤ) * (m - 1)) := by
  have hc : IsCoprime (2 : ℤ) ((m : ℤ) - 1) := by
    obtain ⟨n, rfl⟩ := he
    exact ⟨n, -1, by push_cast; ring⟩
  have hd : IsCoprime (m : ℤ) ((m : ℤ) - 1) := ⟨1, -1, by ring⟩
  let A := 2 ^ (m - 1) * (m : ℤ) ^ m
  let B := ((m : ℤ) - 1) ^ (m - 1)
  have h : IsCoprime A B := (hc.pow_left.mul_left hd.pow_left).pow_right
  obtain ⟨r, s, hrs⟩ := h
  have h₁ : IsCoprime (A - B) A := ⟨-s, r + s, by linear_combination hrs⟩
  have h₂ : IsCoprime (A - B) B := ⟨r, r + s, by linear_combination hrs⟩
  apply (h₁.mul_right h₂).of_isCoprime_of_dvd_right
  exact mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega)))
    (dvd_pow_self _ (by omega))

section Field
variable {K : Type*} [Field K]

/-- Evaluate the polynomial and its derivative at the only possible multiple root. -/
theorem trinomial_common_values (hm : 2 ≤ m) (ha : (m : K) - 1 ≠ 0) :
    let z := 2 * (m : K) / (m - 1)
    let f : K[X] := X ^ m - X + C 2
    f.eval z = 2 * (trinomialDiscFactor m : K) / (m - 1) ^ m ∧
      f.derivative.eval z = (trinomialDiscFactor m : K) / (m - 1) ^ (m - 1) := by
  have h1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  have hpow (x : K) : x ^ m = x ^ (m - 1) * x :=
    (congrArg (x ^ ·) h1.symm).trans (pow_succ _ _)
  have hD : (trinomialDiscFactor m : K) =
      2 ^ (m - 1) * (m : K) ^ m - ((m : K) - 1) ^ (m - 1) := by
    unfold trinomialDiscFactor
    push_cast
    rfl
  dsimp only
  rw [derivative_add, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
    add_zero, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_sub, eval_mul,
    eval_C, eval_pow, eval_X, eval_one, div_pow, div_pow, mul_pow, mul_pow, hD,
    hpow 2, hpow (m : K), hpow ((m : K) - 1)]
  constructor <;> field_simp
  ring

/-- Multiplying the derivative by X and subtracting m times f leaves a linear factor. -/
private theorem trinomial_linear_factor (hm : 2 ≤ m) (ha : (m : K) - 1 ≠ 0) :
    let f : K[X] := X ^ m - X + C 2
    X * derivative f + f * C (-(m : K)) =
      C ((m : K) - 1) * (X - C (2 * (m : K) / (m - 1))) := by
  dsimp only
  have hx : (X : K[X]) ^ (m - 1) * X = X ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [derivative_add, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
    add_zero, mul_sub X, mul_comm X, mul_assoc, hx, mul_sub (C _),
    ← map_mul, mul_div_cancel₀ _ ha, map_sub, map_one, map_neg, map_mul]
  ring

end Field

private theorem trinomial_resultant (hm : 2 ≤ m) (he : Even m) :
    resultant (trinomial m) (trinomial m).derivative m (m - 1) = trinomialDiscFactor m := by
  let f := trinomial m
  let z := 2 * (m : ℚ) / (m - 1)
  have ha : (m : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by omega))
  have hd : f.natDegree = m := trinomial_degree hm
  have hlead : f.coeff m = 1 := by
    rw [← hd, coeff_natDegree]
    change (trinomial m).leadingCoeff = 1
    rw [← intTrinomial_map]
    exact ((intTrinomial_monic hm).map _).leadingCoeff
  have h1 : 1 + (m - 1) = m := by omega
  have hx : resultant f X m 1 = 2 := by
    have heval : f.eval 0 = 2 := by
      simp [f, trinomial, show m ≠ 0 by omega]
    have h := resultant_X_sub_C_right f m 0 hd.le
    rw [C_0, sub_zero, he.neg_one_pow, one_mul, heval] at h
    exact h
  have hmul := resultant_mul_right f X f.derivative m hd.le
  rw [natDegree_X, natDegree_derivative, hd, hx, h1] at hmul
  have hlin := resultant_add_mul_right f (X * derivative f) (C (-(m : ℚ))) m m
    (by simp) hd.le
  have hfact : X * derivative f + f * C (-(m : ℚ)) =
      C ((m : ℚ) - 1) * (X - C z) := trinomial_linear_factor hm ha
  rw [hfact, hmul, resultant_C_mul_right] at hlin
  have hmon := resultant_add_right_deg f (X - C z) m 1 (m - 1) (natDegree_X_sub_C_le _)
  rw [h1, hlead, one_pow, one_mul, resultant_X_sub_C_right _ _ _ hd.le,
    he.neg_one_pow, one_mul] at hmon
  have heval : f.eval z = 2 * (trinomialDiscFactor m : ℚ) / ((m : ℚ) - 1) ^ m :=
    (trinomial_common_values hm ha).1
  rw [hmon, heval, mul_div_cancel₀ _ (pow_ne_zero _ ha)] at hlin
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0) hlin.symm


/-- For an even degree, the discriminant sign simplifies to (-1)^(m/2). -/
private theorem discr_even_of_monic {R : Type*} [CommRing R]
    {f : R[X]} (hm : 2 ≤ m) (he : Even m) (hf : f.Monic) (hd : f.natDegree = m) :
    f.discr = (-1 : R) ^ (m / 2) * resultant f f.derivative m (m - 1) := by
  have hp : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hs : (-1 : R) ^ (m * (m - 1) / 2) = (-1 : R) ^ (m / 2) := by
    rw [← Nat.div_mul_right_comm he.two_dvd, mul_comm (m / 2), pow_mul,
      (Nat.Even.sub_odd (by omega) he odd_one).neg_one_pow]
  have hr := resultant_deriv hp
  rw [hd, hf.leadingCoeff, hs, mul_one] at hr
  rw [hr, ← mul_assoc, ← mul_pow]
  simp

/-- The discriminant over the rationals. -/
theorem trinomial_discr (hm : 2 ≤ m) (he : Even m) :
    (trinomial m).discr = (-1 : ℚ) ^ (m / 2) * (trinomialDiscFactor m : ℚ) := by
  have hmon : (trinomial m).Monic := by
    rw [← intTrinomial_map]
    exact (intTrinomial_monic hm).map _
  rw [discr_even_of_monic hm he hmon (trinomial_degree hm), trinomial_resultant hm he]

/-- The signed polynomial discriminant, as an equality in the integers. -/
theorem intTrinomial_discr (hm : 2 ≤ m) (he : Even m) :
    (intTrinomial m).discr = (-1 : ℤ) ^ (m / 2) * trinomialDiscFactor m := by
  rw [discr_even_of_monic hm he (intTrinomial_monic hm) (intTrinomial_degree hm)]
  congr 1
  apply FaithfulSMul.algebraMap_injective ℤ ℚ
  rw [← resultant_map_map, ← derivative_map, intTrinomial_map, trinomial_resultant hm he]
  simp

theorem abs_intTrinomial_discr (hm : 2 ≤ m) (he : Even m) :
    |(intTrinomial m).discr| = trinomialDiscFactor m := by
  rw [intTrinomial_discr hm he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (trinomialDiscFactor_pos hm)]

section Reduction

variable {K : Type*} [Field K]

/-- If the discriminant vanishes, the denominator m-1 is still invertible. -/
theorem trinomial_sub_one_ne_zero (hm : 2 ≤ m) (he : Even m)
    (hD : (trinomialDiscFactor m : K) = 0) : (m : K) - 1 ≠ 0 := by
  have h := (trinomialDiscFactor_coprime hm he).of_mul_right_right.map (Int.castRingHom K)
  simpa [hD] using h.ne_zero_or_ne_zero

/-- The excess multiplicity of a root is bounded by its multiplicity
in the linear combination X f' - m f. -/
private theorem trinomial_multiplicity_bound (hm : 2 ≤ m) (ha : (m : K) - 1 ≠ 0)
    (x : K) [DecidableEq K] :
    rootMultiplicity x (X ^ m - X + C 2) ≤
      (if x = 2 * (m : K) / (m - 1) then 1 else 0) + 1 := by
  let f : K[X] := X ^ m - X + C 2
  let z := 2 * (m : K) / (m - 1)
  have hc : C ((m : K) - 1) ≠ 0 := C_ne_zero.mpr ha
  have hn := mul_ne_zero hc (X_sub_C_ne_zero z)
  have hd := f.pow_rootMultiplicity_dvd x
  have hd' : (X - C x) ^ (f.rootMultiplicity x - 1) ∣ f :=
    (pow_dvd_pow _ (Nat.sub_le _ _)).trans hd
  have h : (X - C x) ^ (f.rootMultiplicity x - 1) ∣
      C ((m : K) - 1) * (X - C z) := by
    rw [← show X * derivative f + f * C (-(m : K)) =
        C ((m : K) - 1) * (X - C z) from trinomial_linear_factor hm ha]
    exact dvd_add (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hd) _)
      (dvd_mul_of_dvd_left hd' _)
  have hbound := (le_rootMultiplicity_iff hn).mpr h
  rw [rootMultiplicity_mul hn, rootMultiplicity_C, zero_add, rootMultiplicity_X_sub_C] at hbound
  exact Nat.sub_le_iff_le_add.mp hbound

/-- Exact multiplicities over any field where the integer discriminant maps to zero. -/
theorem trinomial_repeated_root (hm : 2 ≤ m) (he : Even m)
    (hD : (trinomialDiscFactor m : K) = 0) :
    let z := 2 * (m : K) / (m - 1)
    let f : K[X] := X ^ m - X + C 2
    (m : K) - 1 ≠ 0 ∧ f.rootMultiplicity z = 2 ∧
      ∀ x : K, f.IsRoot x → x ≠ z → f.rootMultiplicity x = 1 := by
  classical
  intro z f
  have ha := trinomial_sub_one_ne_zero hm he hD
  have hmap : (intTrinomial m).map (algebraMap ℤ K) = f := by
    unfold intTrinomial
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]
  have hn : f ≠ 0 := hmap ▸ ((intTrinomial_monic hm).map (algebraMap ℤ K)).ne_zero
  have hb (x : K) : f.rootMultiplicity x ≤ (if x = z then 1 else 0) + 1 :=
    trinomial_multiplicity_bound hm ha x
  refine ⟨ha, ?_, ?_⟩
  · have hd : 1 < f.rootMultiplicity z := by
      rw [one_lt_rootMultiplicity_iff_isRoot hn, IsRoot.def, IsRoot.def]
      have hh := trinomial_common_values hm ha
      simpa only [hD, mul_zero, zero_div] using hh
    have hl := hb z
    simp only [↓reduceIte] at hl
    omega
  · intro x hx hne
    have hl := hb x
    simp only [hne, ↓reduceIte] at hl
    exact le_antisymm hl ((rootMultiplicity_pos hn).mpr hx)

/-- In every field of characteristic p dividing the discriminant, the reduction
has exactly one double root at 2m/(m-1) and all its other roots are simple. -/
theorem trinomial_double_root (K : Type*) [Field K] {p : ℕ} [CharP K p]
    (hm : 2 ≤ m) (he : Even m) (hp : (p : ℤ) ∣ (intTrinomial m).discr) :
    let z := 2 * (m : K) / (m - 1)
    let f := (intTrinomial m).map (algebraMap ℤ K)
    (m : K) - 1 ≠ 0 ∧ f.rootMultiplicity z = 2 ∧
      ∀ x : K, f.IsRoot x → x ≠ z → f.rootMultiplicity x = 1 := by
  have hD := (CharP.intCast_eq_zero_iff K p _).mpr hp
  rw [intTrinomial_discr hm he, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hD
  have h := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  unfold intTrinomial
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]
  exact trinomial_repeated_root hm he h

/-- In a splitting field the reduction has exactly m-1 distinct roots. -/
theorem trinomial_reduction_ncard (hm : 2 ≤ m) (he : Even m)
    (hD : (trinomialDiscFactor m : K) = 0)
    (hs : (X ^ m - X + C 2 : K[X]).Splits) :
    ((X ^ m - X + C 2 : K[X]).rootSet K).ncard = m - 1 := by
  classical
  let f : K[X] := X ^ m - X + C 2
  have hdeg : f.natDegree = m := by
    unfold f
    rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]
    exact hm
  have hcount : f.roots.card = m := hs.natDegree_eq_card_roots.symm.trans hdeg
  have hne : ¬ f.roots.Nodup := by
    intro h
    have hx := Multiset.nodup_iff_count_le_one.mp h (2 * (m : K) / (m - 1))
    rw [count_roots, show f.rootMultiplicity _ = 2 from
        (trinomial_repeated_root hm he hD).2.1] at hx
    omega
  have hlt := lt_of_le_of_ne f.roots.toFinset_card_le
    (mt Multiset.toFinset_card_eq_card_iff_nodup.mp hne)
  have hlow := RSFBase.trinomial_ncard_add_one hm he hs
  have heq : (f.rootSet K).ncard = f.roots.toFinset.card := by
    rw [rootSet_def, Set.ncard_coe_finset, aroots_def, Algebra.algebraMap_self, map_id]
  change (f.rootSet K).ncard = _
  change m ≤ (f.rootSet K).ncard + 1 at hlow
  omega

end Reduction

/-- The signed discriminant always admits the square-factor decomposition
used in the statements on the coefficient order. -/
theorem exists_trinomial_discr_factorization (hm : 2 ≤ m) (hev : Even m) :
    ∃ (c : ℕ) (d : ℤ), 0 < c ∧ Squarefree d ∧ (intTrinomial m).discr = (c : ℤ) ^ 2 * d := by
  obtain ⟨e, d, he, hd⟩ := exists_sq_mul_squarefree (intTrinomial m).discr
  refine ⟨e.natAbs, d, ?_, hd, by rw [Int.natAbs_sq, he]⟩
  have hpos : 0 < |(intTrinomial m).discr| := by
    rw [abs_intTrinomial_discr hm hev]
    exact trinomialDiscFactor_pos hm
  apply Int.natAbs_pos.mpr
  intro hz
  rw [← he, hz] at hpos
  simp at hpos

end RSF

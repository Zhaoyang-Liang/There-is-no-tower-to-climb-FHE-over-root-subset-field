import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span

/-! # The conductor of an integral subalgebra

The conductor is regarded as an ideal of the smaller algebra. The integrality
test only needs a nonzero element of the conductor and module finiteness.
-/

noncomputable section
namespace RSFBase
open NumberField

variable {K : Type*} [Field K] (A : Subalgebra ℤ K)

/-- The conductor in A of the integral closure of ℤ in K. -/
def orderConductor : Ideal A where
  carrier := {x | ∀ y : K, IsIntegral ℤ y → x.val * y ∈ A}
  zero_mem' := by intro y _; simp
  add_mem' := by
    intro a b ha hb y hy
    change (a.val + b.val) * y ∈ A
    rw [add_mul]
    exact A.add_mem (ha y hy) (hb y hy)
  smul_mem' := by
    intro a b hb y hy
    change a.val * b.val * y ∈ A
    rw [mul_assoc]
    exact A.mul_mem a.property (hb y hy)

theorem mem_orderConductor {x : A} :
    x ∈ orderConductor A ↔ ∀ y : K, IsIntegral ℤ y → x.val * y ∈ A := Iff.rfl

/-- The ambient-field definition already forces its argument to lie in A. -/
theorem mem_orderConductor_ambient (x : K) :
    (∀ y : K, IsIntegral ℤ y → x * y ∈ A) ↔ ∃ a : A, a ∈ orderConductor A ∧ a.val = x := by
  constructor
  · intro h
    exact ⟨⟨x, by simpa using h 1 isIntegral_one⟩, h, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha

/-- Multiplication by an integral element preserves the conductor as a
subset of the ambient field. -/
theorem orderConductor_mul_integral {x : A} (hx : x ∈ orderConductor A)
    {y : K} (hy : IsIntegral ℤ y) :
    (⟨x.val * y, (mem_orderConductor A).mp hx y hy⟩ : A) ∈ orderConductor A := by
  intro z hz
  change x.val * y * z ∈ A
  rw [mul_assoc]
  exact (mem_orderConductor A).mp hx _ (hy.mul hz)

/-- If the conductor is nonzero, a field element is integral precisely when
multiplying the conductor by it lands in A. -/
theorem isIntegral_iff_mul_orderConductor_mem [Module.Finite ℤ A]
    {c : A} (hc : c ≠ 0) (hmem : c ∈ orderConductor A) (y : K) :
    IsIntegral ℤ y ↔ ∀ x ∈ orderConductor A, x.val * y ∈ A := by
  constructor
  · exact fun hy x hx => (mem_orderConductor A).mp hx y hy
  · intro h
    let M := ((orderConductor A).restrictScalars ℤ).map A.val.toLinearMap
    apply isIntegral_of_smul_mem_submodule M _ _ y
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x.val * y, h x hx⟩, ?_, ?_⟩
      · change (⟨x.val * y, h x hx⟩ : A) ∈ orderConductor A
        intro z hz
        have he := h _ (orderConductor_mul_integral A hx hz)
        change x.val * z * y ∈ A at he
        change x.val * y * z ∈ A
        rwa [mul_right_comm]
      · exact mul_comm _ _
    · exact (Submodule.ne_bot_iff _).mpr ⟨c.val, ⟨c, hmem, rfl⟩,
        fun h0 => hc (Subtype.ext h0)⟩
    · exact Submodule.FG.map _ (IsNoetherian.noetherian _)

/-- Two conductor generators give a two-multiplication test for integrality. -/
theorem isIntegral_iff_of_orderConductor_eq_pair [Module.Finite ℤ A]
    {c ρ : A} (hc : c ≠ 0) (hC : orderConductor A = Ideal.span {c, ρ}) (y : K) :
    IsIntegral ℤ y ↔ c.val * y ∈ A ∧ ρ.val * y ∈ A := by
  have hcm : c ∈ orderConductor A := hC.symm ▸ Ideal.subset_span (by simp)
  have hρm : ρ ∈ orderConductor A := hC.symm ▸ Ideal.subset_span (by simp)
  rw [isIntegral_iff_mul_orderConductor_mem A hc hcm y]
  constructor
  · exact fun h => ⟨h _ hcm, h _ hρm⟩
  · rintro ⟨hy, hy'⟩ x hx
    rw [hC] at hx
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    change (a.val * c.val + b.val * ρ.val) * y ∈ A
    rw [add_mul, mul_assoc, mul_assoc]
    exact A.add_mem (A.mul_mem a.property hy) (A.mul_mem b.property hy')

variable (η : K) (hr : ∀ x : K, IsIntegral ℤ x ↔ ∃ a b : A, x = a.val + η * b.val)

include hr in
theorem integral_generator : IsIntegral ℤ η :=
  (hr η).mpr ⟨0, 1, by simp⟩

include hr in
/-- For a two-generator extension, membership in the conductor is a single
multiplication test. -/
theorem mem_orderConductor_iff_mul_eta {x : A} :
    x ∈ orderConductor A ↔ x.val * η ∈ A := by
  constructor
  · exact fun hx => (mem_orderConductor A).mp hx η (integral_generator A η hr)
  · intro hx y hy
    obtain ⟨a, b, rfl⟩ := (hr y).mp hy
    rw [mul_add, ← mul_assoc]
    exact A.add_mem (A.mul_mem x.property a.property) (A.mul_mem hx b.property)

end RSFBase

namespace RSFBase
open NumberField

variable {K : Type*} [Field K] (A : Subalgebra ℤ K)
    (η : K) (hr : ∀ x : K, IsIntegral ℤ x ↔ ∃ a b : A, x = a.val + η * b.val)
    (i : A →ₐ[ℤ] 𝓞 K) (hi : ∀ a : A, (i a : K) = a.val)

/-- Multiplication by η identifies the additive quotient of A by its conductor
with the quotient of the ring of integers by A. -/
def conductorQuotientEquiv :
    (A ⧸ orderConductor A) ≃+ ((𝓞 K) ⧸ i.toLinearMap.range) := by
  let u : 𝓞 K := ⟨η, integral_generator A η hr⟩
  let f := i.toLinearMap.range.mkQ.comp ((LinearMap.mulRight ℤ u).comp i.toLinearMap)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨a, b, hx⟩ := (hr (x : K)).mp x.property
    refine ⟨b, (Submodule.Quotient.eq _).mpr ⟨-a, ?_⟩⟩
    apply RingOfIntegers.ext
    change (i (-a) : K) = (i b : K) * η - (x : K)
    rw [hi, hi, hx]
    change -a.val = _
    ring
  have he : (orderConductor A).restrictScalars ℤ = f.ker := by
    ext x
    change x ∈ orderConductor A ↔ f x = 0
    rw [mem_orderConductor_iff_mul_eta A η hr]
    change _ ↔ i.toLinearMap.range.mkQ (i x * u) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · intro hx
      refine ⟨⟨_, hx⟩, RingOfIntegers.ext ?_⟩
      change (i ⟨_, hx⟩ : K) = (i x : K) * η
      rw [hi, hi]
    · rintro ⟨a, ha⟩
      have h := congrArg (fun z : 𝓞 K => (z : K)) ha
      change (i a : K) = (i x : K) * η at h
      rw [hi, hi] at h
      exact h ▸ a.property
  exact ((Submodule.quotEquivOfEq _ _ he).trans
    (f.quotKerEquivOfSurjective hs)).toAddEquiv

/-- The quotient equivalence sends the class of x to the class of xη. -/
theorem conductorQuotientEquiv_mk (a : A) :
    conductorQuotientEquiv A η hr i hi (Ideal.Quotient.mk (orderConductor A) a) =
      i.toLinearMap.range.mkQ (i a * ⟨η, integral_generator A η hr⟩) := by
  rfl

include hr hi in
theorem card_quotient_orderConductor :
    Nat.card (A ⧸ orderConductor A) = Nat.card ((𝓞 K) ⧸ i.toLinearMap.range) :=
  Nat.card_congr (conductorQuotientEquiv A η hr i hi).toEquiv

end RSFBase

import Artifact.Support.NumberTheory.OrderConductor

/-! # Intermediate orders in a two-generator extension

If the ring of integers is A + ηA and η² lies in A, the ideals above the
conductor are order-isomorphic to the intermediate integral subalgebras.
-/

noncomputable section
namespace RSFBase

variable {K : Type*} [Field K] (A : Subalgebra ℤ K) (η : K)

/-- The subalgebra A + ηI. The condition on η² gives closure under multiplication. -/
def etaOrder (hη : η ^ 2 ∈ A) (I : Ideal A) : Subalgebra ℤ K where
  carrier := {x | ∃ a b : A, b ∈ I ∧ x = a.val + η * b.val}
  algebraMap_mem' z := ⟨algebraMap ℤ A z, 0, I.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a + c, b + d, I.add_mem hb hd, ?_⟩
    change _ = a.val + c.val + η * (b.val + d.val)
    ring
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * c + ⟨η ^ 2, hη⟩ * b * d, a * d + c * b,
      I.add_mem (I.mul_mem_left _ hd) (I.mul_mem_left _ hb), ?_⟩
    change _ = a.val * c.val + η ^ 2 * b.val * d.val + η * (a.val * d.val + c.val * b.val)
    ring

theorem mem_etaOrder (hη : η ^ 2 ∈ A) (I : Ideal A) {x : K} :
    x ∈ etaOrder A η hη I ↔ ∃ a b : A, b ∈ I ∧ x = a.val + η * b.val := Iff.rfl

theorem le_etaOrder (hη : η ^ 2 ∈ A) (I : Ideal A) : A ≤ etaOrder A η hη I :=
  fun x hx => ⟨⟨x, hx⟩, 0, I.zero_mem, by simp⟩

/-- The possible coefficients of η in an intermediate algebra. -/
def etaIdeal (R : Subalgebra ℤ K) (hA : A ≤ R) : Ideal A where
  carrier := {x | x.val * η ∈ R}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (a.val + b.val) * η ∈ R
    rw [add_mul]
    exact R.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change a.val * b.val * η ∈ R
    rw [mul_assoc]
    exact R.mul_mem (hA a.property) hb

theorem mem_etaIdeal (R : Subalgebra ℤ K) (hA : A ≤ R) {x : A} :
    x ∈ etaIdeal A η R hA ↔ x.val * η ∈ R := Iff.rfl

variable (hη : η ^ 2 ∈ A)
    (hr : ∀ x : K, IsIntegral ℤ x ↔ ∃ a b : A, x = a.val + η * b.val)

include hr in
theorem etaOrder_le_integralClosure (I : Ideal A) :
    etaOrder A η hη I ≤ integralClosure ℤ K := by
  rintro _ ⟨a, b, _, rfl⟩
  exact (hr _).mpr ⟨a, b, rfl⟩

include hr in
theorem orderConductor_le_etaIdeal (R : Subalgebra ℤ K) (hA : A ≤ R) :
    orderConductor A ≤ etaIdeal A η R hA :=
  fun _ hx => hA ((mem_orderConductor_iff_mul_eta A η hr).mp hx)

include hr in
/-- A coefficient is determined modulo the conductor, so an ideal containing
the conductor is recovered exactly from its associated order. -/
theorem mul_eta_mem_etaOrder_iff {I : Ideal A} (hI : orderConductor A ≤ I) {x : A} :
    x.val * η ∈ etaOrder A η hη I ↔ x ∈ I := by
  constructor
  · rintro ⟨a, b, hb, he⟩
    have hxb : x - b ∈ orderConductor A := by
      rw [mem_orderConductor_iff_mul_eta A η hr]
      change (x.val - b.val) * η ∈ A
      rw [sub_mul, he, mul_comm η b.val, add_sub_cancel_right]
      exact a.property
    simpa using I.add_mem (hI hxb) hb
  · intro hx
    exact ⟨0, x, hx, by simp [mul_comm]⟩

include hr in
theorem etaOrder_etaIdeal (R : Subalgebra ℤ K) (hA : A ≤ R) (hR : R ≤ integralClosure ℤ K) :
    etaOrder A η hη (etaIdeal A η R hA) = R := by
  ext x
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    apply R.add_mem (hA a.property)
    rw [mul_comm]
    exact hb
  · intro hx
    obtain ⟨a, b, he⟩ := (hr x).mp (hR hx)
    refine ⟨a, b, ?_, he⟩
    rw [mem_etaIdeal, mul_comm]
    rw [he] at hx
    simpa using R.sub_mem hx (hA a.property)

/-- The inclusion-preserving correspondence I ↦ A + ηI, with inverse
R ↦ {x ∈ A | xη ∈ R}. -/
def intermediateOrderEquiv :
    {I : Ideal A // orderConductor A ≤ I} ≃o
      {R : Subalgebra ℤ K // A ≤ R ∧ R ≤ integralClosure ℤ K} where
  toFun I := ⟨etaOrder A η hη I.val, le_etaOrder A η hη I.val,
    etaOrder_le_integralClosure A η hη hr I.val⟩
  invFun R := ⟨etaIdeal A η R.val R.property.1, orderConductor_le_etaIdeal A η hr _ R.property.1⟩
  left_inv I := Subtype.ext (Ideal.ext fun _ => mul_eta_mem_etaOrder_iff A η hη hr I.property)
  right_inv R := Subtype.ext (etaOrder_etaIdeal A η hη hr R.val R.property.1 R.property.2)
  map_rel_iff' := by
    intro I J
    change etaOrder A η hη I.val ≤ etaOrder A η hη J.val ↔ I.val ≤ J.val
    constructor
    · intro h x hx
      exact (mul_eta_mem_etaOrder_iff A η hη hr J.property).mp
        (h ((mul_eta_mem_etaOrder_iff A η hη hr I.property).mpr hx))
    · rintro h _ ⟨a, b, hb, he⟩
      exact ⟨a, b, h hb, he⟩

theorem mem_intermediateOrderEquiv (I : {I : Ideal A // orderConductor A ≤ I}) (x : K) :
    x ∈ (intermediateOrderEquiv A η hη hr I).val ↔
      ∃ a b : A, b ∈ I.val ∧ x = a.val + η * b.val := Iff.rfl

theorem mem_intermediateOrderEquiv_symm
    (R : {R : Subalgebra ℤ K // A ≤ R ∧ R ≤ integralClosure ℤ K}) (x : A) :
    x ∈ ((intermediateOrderEquiv A η hη hr).symm R).val ↔ x.val * η ∈ R.val := Iff.rfl

end RSFBase

import Artifact.Support.LinearAlgebra.ConjugateSplit

/-! # Packing real inputs on pairs and fixed points -/

noncomputable section
namespace RSFBase
open scoped ComplexConjugate

variable {ι τ : Type*} [LinearOrder τ] {c : Equiv.Perm ι} {key : ι → τ}

/-- The smaller index receives i, its mate receives −i, and fixed points receive zero. -/
def packingSign (c : Equiv.Perm ι) (key : ι → τ) (i : ι) : ℂ :=
  if key i < key (c i) then Complex.I else if key (c i) < key i then -Complex.I else 0

theorem packingSign_left (i : ι) (h : key i < key (c i)) :
    packingSign c key i = Complex.I := ite_eq_left h

theorem packingSign_right (i : ι) (h : key (c i) < key i) :
    packingSign c key i = -Complex.I := by
  rw [packingSign, ite_eq_right h.not_gt, ite_eq_left h]

theorem packingSign_fixed (key : ι → τ) (i : ι) (h : c i = i) :
    packingSign c key i = 0 := by
  simp [packingSign, h]

theorem conjVector_packingSign (hc : Function.Involutive c) (key : ι → τ) :
    ConjVector c (packingSign c key) := by
  intro i
  rcases lt_trichotomy (key i) (key (c i)) with h | h | h
  · simp [packingSign, hc i, h, h.not_gt]
  · simp [packingSign, hc i, h]
  · simp [packingSign, hc i, h, h.not_gt]

/-- Select one real input in each pair and duplicate it in the two slots. -/
def packFirst (c : Equiv.Perm ι) (key : ι → τ) (x : ι → ℂ) : ι → ℂ :=
  splitPlus c x + packingSign c key * splitMinus c x

def packSecond (c : Equiv.Perm ι) (key : ι → τ) (x : ι → ℂ) : ι → ℂ :=
  splitPlus c x - packingSign c key * splitMinus c x

theorem conjVector_pack (hc : Function.Involutive c) (key : ι → τ) (x : ι → ℂ) :
    ConjVector c (packFirst c key x) ∧ ConjVector c (packSecond c key x) := by
  have hu := conjVector_splitPlus hc x
  have hv := (conjVector_packingSign hc key).mul (conjVector_splitMinus hc x)
  exact ⟨hu.add hv, hu.sub hv⟩

/-- Explicit formulas on real inputs, valid also at fixed points. -/
theorem pack_real_apply (hk : Function.Injective key) (c : Equiv.Perm ι)
    (x : ι → ℝ) (i : ι) :
    packFirst c key (fun j => (x j : ℂ)) i =
      (if key i ≤ key (c i) then (x i : ℂ) else (x (c i) : ℂ)) ∧
    packSecond c key (fun j => (x j : ℂ)) i =
      (if key i ≤ key (c i) then (x (c i) : ℂ) else (x i : ℂ)) := by
  simp only [packFirst, packSecond, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, splitPlus,
    splitMinus, Complex.conj_ofReal]
  rcases lt_trichotomy (key i) (key (c i)) with h | h | h
  · rw [packingSign_left i h, ite_eq_left h.le, ite_eq_left h.le]
    constructor <;> field_simp [Complex.I_ne_zero] <;> ring
  · rw [← hk h]
    simp
  · rw [packingSign_right i h, ite_eq_right h.not_ge, ite_eq_right h.not_ge]
    constructor <;> field_simp [Complex.I_ne_zero] <;> ring

theorem pack_real_pair (hc : Function.Involutive c) (hk : Function.Injective key)
    (x : ι → ℝ) (i : ι) (h : key i < key (c i)) :
    let u := packFirst c key (fun j => (x j : ℂ))
    let v := packSecond c key (fun j => (x j : ℂ))
    (u i, u (c i)) = ((x i : ℂ), (x i : ℂ)) ∧
    (v i, v (c i)) = ((x (c i) : ℂ), (x (c i) : ℂ)) := by
  dsimp only
  simp only [(pack_real_apply hk c x i).1, (pack_real_apply hk c x i).2,
    (pack_real_apply hk c x (c i)).1, (pack_real_apply hk c x (c i)).2,
    hc i, ite_eq_left h.le, ite_eq_right h.not_ge, and_self]

theorem pack_real_fixed (key : ι → τ) (x : ι → ℝ) (i : ι) (hi : c i = i) :
    let v := fun j => (x j : ℂ)
    splitMinus c v i = 0 ∧
      packFirst c key v i = (x i : ℂ) ∧ packSecond c key v i = (x i : ℂ) := by
  simp [packFirst, packSecond, splitPlus, splitMinus, hi]

def unpackPlus (x y : ι → ℂ) (i : ι) : ℂ := (x i + y i) / 2

def unpackMinus (w x y : ι → ℂ) (i : ι) : ℂ := w i * (y i - x i) / 2

/-- Inverting the two packing equations recovers the split vector. -/
theorem unpack_real (hk : Function.Injective key) (c : Equiv.Perm ι) (x : ι → ℝ) :
    let v := fun i => (x i : ℂ)
    let a := packFirst c key v
    let b := packSecond c key v
    unpackPlus a b = splitPlus c v ∧ unpackMinus (packingSign c key) a b = splitMinus c v := by
  dsimp only
  constructor
  · funext i
    simp only [unpackPlus, packFirst, packSecond, Pi.add_apply, Pi.sub_apply]
    ring
  · funext i
    simp only [unpackMinus, packFirst, packSecond, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rcases lt_trichotomy (key i) (key (c i)) with h | h | h
    · rw [packingSign_left i h]
      ring_nf
      simp [Complex.I_sq]
    · simp [splitMinus, ← hk h]
    · rw [packingSign_right i h]
      ring_nf
      simp [Complex.I_sq]

/-- Any real scalar operation, including the exact sine, can be performed
independently in the two arrays before undoing the packing. -/
theorem unpack_real_map (hk : Function.Injective key) (c : Equiv.Perm ι) (x : ι → ℝ)
    (f : ℝ → ℝ) (F : ℂ → ℂ) (hF : ∀ t : ℝ, F t = (f t : ℂ)) :
    let v := fun i => (x i : ℂ)
    let a := F ∘ packFirst c key v
    let b := F ∘ packSecond c key v
    unpackPlus a b + Complex.I • unpackMinus (packingSign c key) a b =
      fun i => (f (x i) : ℂ) := by
  let y := fun i => ((f ∘ x) i : ℂ)
  have ha : F ∘ packFirst c key (fun i => (x i : ℂ)) = packFirst c key y := by
    funext i
    unfold y
    rw [Function.comp_apply, (pack_real_apply hk c x i).1, (pack_real_apply hk c (f ∘ x) i).1]
    split <;> exact hF _
  have hb : F ∘ packSecond c key (fun i => (x i : ℂ)) = packSecond c key y := by
    funext i
    unfold y
    rw [Function.comp_apply, (pack_real_apply hk c x i).2, (pack_real_apply hk c (f ∘ x) i).2]
    split <;> exact hF _
  have h := unpack_real hk c (f ∘ x)
  dsimp only at h ⊢
  rw [ha, hb]
  unfold y
  rw [ h.1, h.2, split_reconstruct]
  rfl

end RSFBase

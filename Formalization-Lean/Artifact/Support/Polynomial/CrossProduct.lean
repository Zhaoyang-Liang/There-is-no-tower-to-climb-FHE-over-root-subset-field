import Artifact.Support.Polynomial.VandermondeDiscriminant
import Artifact.Support.Combinatorics.SubsetMultiplicity

/-!
# Products of differences across a subset and its complement

For a fixed selection of roots, separate the internal differences from the
differences with the unselected roots. Across all selections of a given size,
each ordered pair occurs with the same multiplicity.
-/

namespace RSFBase
open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {k : ℕ}

/-- The product of differences from selected to unselected roots. -/
def crossProduct (v : ι → R) (T : Finset ι) : R :=
  ∏ i ∈ T, ∏ j ∈ Tᶜ, (v i - v j)

theorem crossProduct_ne_zero [IsDomain R] {v : ι → R}
    (hv : Function.Injective v) (T : Finset ι) : crossProduct v T ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr (hv.ne (fun hij => Finset.mem_compl.mp hj (hij ▸ hi)))

/-- The derivatives at the selected roots contribute the internal Vandermonde
square with its sign and the remaining differences across the two blocks. -/
theorem prod_erase_eq_crossProduct (v : ι → R) (t : Fin k ↪ ι)
    (T : Finset ι) (ht : Finset.univ.map t = T) :
    (∏ i ∈ T, ∏ j ∈ Finset.univ.erase i, (v i - v j)) =
      (-1 : R) ^ k.choose 2 * (vandermonde (v ∘ t)).det ^ 2 * crossProduct v T := by
  have hinner : (∏ i ∈ T, ∏ j ∈ T.erase i, (v i - v j)) =
      (-1 : R) ^ k.choose 2 * (vandermonde (v ∘ t)).det ^ 2 := by
    rw [Nat.choose_two_right, ← prod_offDiag_eq_det_vandermonde_sq, ← ht, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.map_erase, Finset.prod_map, Finset.compl_singleton]
    rfl
  rw [← hinner, crossProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have he : Finset.univ.erase i = T.erase i ∪ Tᶜ := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_compl]
    by_cases h : j = i
    · simp [h, hi]
    · simp [h, em]
  rw [he, Finset.prod_union]
  exact disjoint_compl_right.mono_left (Finset.erase_subset _ _)

/-- Any multiplicative weight on ordered pairs occurs with uniform multiplicity
in the product over all subsets of the prescribed positive size. -/
theorem prod_powersetCard_prod_cross {M : Type*} [CommMonoid M]
    (hk : 1 ≤ k) (f : ι → ι → M) :
    (∏ T : Set.powersetCard ι k, ∏ i ∈ T.val, ∏ j ∈ T.valᶜ, f i j) =
      (∏ i, ∏ j ∈ ({i} : Finset ι)ᶜ, f i j) ^ (Fintype.card ι - 2).choose (k - 1) := by
  have he (T : Set.powersetCard ι k) :
      (∏ i ∈ T.val, ∏ j ∈ T.valᶜ, f i j) =
        ∏ i : ι, ∏ j : ι, if i ∈ T.val ∧ j ∈ T.valᶜ then f i j else 1 := by
    simp only [ite_and, ← Finset.ite_prod_one, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [he, Finset.mem_compl]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hoff : (∏ j ∈ ({i} : Finset ι)ᶜ, f i j) =
      ∏ j : ι, if j ∈ ({i} : Finset ι)ᶜ then f i j else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hoff, Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp
  simp only [Finset.mem_compl, Finset.mem_singleton, Ne.symm hij, not_false_eq_true, ite_true]
  refine (Finset.prod_subtype (p := fun s => s ∈ Set.powersetCard ι k)
    (Finset.univ.powersetCard k) (fun _ => Finset.mem_powersetCard_univ)
    (fun T : Finset ι => if i ∈ T ∧ j ∉ T then f i j else 1)).symm.trans ?_
  rw [← Finset.prod_filter, Finset.prod_const, card_finset_mem_notMem hk hij]

/-- The product of the cross differences has one signed Vandermonde square
for each choice of the other k-1 labels. -/
theorem prod_crossProduct {m : ℕ} (hk : 1 ≤ k) (v : Fin m → R) :
    (∏ T : Set.powersetCard (Fin m) k, crossProduct v T.val) =
      (-1 : R) ^ (m.choose 2 * (m - 2).choose (k - 1)) *
        ((vandermonde v).det ^ 2) ^ (m - 2).choose (k - 1) := by
  unfold crossProduct
  rw [prod_powersetCard_prod_cross hk (fun i j => v i - v j), Fintype.card_fin,
    prod_offDiag_eq_det_vandermonde_sq, mul_pow, ← pow_mul, Nat.choose_two_right]

/-- A ring homomorphism transports each cross product. -/
theorem map_crossProduct {S : Type*} [CommRing S] (φ : R →+* S)
    (v : ι → R) (T : Finset ι) :
    φ (crossProduct v T) = crossProduct (φ ∘ v) T := by
  simp only [crossProduct, map_prod, map_sub, Function.comp_apply]

/-- Renumbering the roots also renumbers the selected subset. -/
theorem crossProduct_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : ι → R) (e : κ ≃ ι) (T : Finset κ) :
    crossProduct (v ∘ e) T = crossProduct v (T.map e.toEmbedding) := by
  unfold crossProduct
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.prod_equiv e (fun j => ?_) (fun _ _ => rfl)
  rw [Finset.mem_compl, Finset.mem_compl]
  exact not_congr (Finset.mem_map' e.toEmbedding).symm

/-- The determinant formula for labels of any finite type, given an enumeration
for the Vandermonde matrix. -/
theorem prod_crossProduct_of_equiv {m : ℕ} (hk : 1 ≤ k) (v : ι → R)
    (e : Fin m ≃ ι) :
    (∏ T : Set.powersetCard ι k, crossProduct v T.val) =
      (-1 : R) ^ (m.choose 2 * (m - 2).choose (k - 1)) *
        ((vandermonde (v ∘ e)).det ^ 2) ^ (m - 2).choose (k - 1) := by
  rw [← prod_crossProduct hk (v ∘ e)]
  unfold crossProduct
  rw [prod_powersetCard_prod_cross hk (fun i j => v i - v j),
    prod_powersetCard_prod_cross hk (fun i j => (v ∘ e) i - (v ∘ e) j),
    Fintype.card_congr e]
  congr 1
  symm
  refine Fintype.prod_equiv e _ _ fun i => ?_
  refine Finset.prod_equiv e (fun j => ?_) (fun _ _ => rfl)
  simp only [Finset.mem_compl, Finset.mem_singleton, e.injective.eq_iff]

end RSFBase

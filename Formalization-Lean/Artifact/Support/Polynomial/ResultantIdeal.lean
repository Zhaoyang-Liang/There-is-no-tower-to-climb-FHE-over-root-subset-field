import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Resultant ideals when the two polynomials generate X -/

namespace RSFBase

open Polynomial

variable {R : Type*} [CommRing R]

/-- With a monic first polynomial, enlarging the degree bound on the second
polynomial does not change the resultant. -/
theorem resultant_right_degree_of_monic (G H : R[X]) (hG : G.Monic)
    {n N : ℕ} (hn : H.natDegree ≤ n) (hN : n ≤ N) :
    resultant G H G.natDegree N = resultant G H G.natDegree n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [resultant_add_right_deg G H _ _ d hn, coeff_natDegree, hG.leadingCoeff, one_pow, one_mul]

/-- The resultant with G divides the resultant of G with every element
of the ideal (G,H). Padding both degrees avoids assumptions on zero divisors. -/
theorem resultant_dvd_resultant_of_mem_span (G H P : R[X]) (hG : G.Monic)
    (hP : P ∈ Ideal.span {G, H}) : G.resultant H ∣ G.resultant P := by
  obtain ⟨a, b, he⟩ := Ideal.mem_span_pair.mp hP
  have he' : H * b + G * a = P := by rw [add_comm, mul_comm G, mul_comm H, he]
  let N := P.natDegree + (H.natDegree + b.natDegree) + (a.natDegree + G.natDegree)
  have h := resultant_add_mul_right G (H * b) a G.natDegree N (by unfold N; omega) le_rfl
  rw [he', resultant_right_degree_of_monic G P hG le_rfl (by unfold N; omega),
    resultant_right_degree_of_monic G (H * b) hG natDegree_mul_le (by unfold N; omega),
    resultant_mul_right G H b _ le_rfl] at h
  exact ⟨_, h⟩

/-- Taking P=X gives divisibility of the constant coefficient. -/
theorem resultant_dvd_coeff_zero_of_X_mem (G H : R[X]) (hG : G.Monic)
    (hX : X ∈ Ideal.span {G, H}) : G.resultant H ∣ G.coeff 0 := by
  have hd := resultant_dvd_resultant_of_mem_span G H X hG hX
  have he : resultant X G 1 G.natDegree = G.coeff 0 := by
    have h := resultant_X_sub_C_left G G.natDegree 0 le_rfl
    rw [C_0, sub_zero, ← coeff_zero_eq_eval_zero] at h
    exact h
  rw [← he, resultant_comm X G, resultant_right_degree_of_monic G X hG le_rfl natDegree_X_le]
  exact dvd_mul_of_dvd_right hd _

/-- Bézout's identity for the resultant, evaluated at zero. -/
theorem resultant_mem_span_coeff_zero (G H : R[X]) (hG : G.Monic) :
    G.resultant H ∈ Ideal.span {G.coeff 0, H.coeff 0} := by
  by_cases hd : G.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hG hd
    simp
    exact Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨p, q, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant G H le_rfl le_rfl (Or.inl hd)
  have h := congrArg (fun f : R[X] => f.coeff 0) he
  simp only [coeff_add, mul_coeff_zero, coeff_C_zero] at h
  exact Ideal.mem_span_pair.mpr ⟨p.coeff 0, q.coeff 0, by rw [mul_comm, mul_comm (q.coeff 0), h]⟩

/-- If X belongs to (G,H), their resultant generates the ideal of their two
constant coefficients over an arbitrary commutative ring. -/
theorem span_resultant_eq_span_coeff_zero (G H : R[X]) (hG : G.Monic) (hH : H.Monic)
    (hX : X ∈ Ideal.span {G, H}) :
    Ideal.span {G.resultant H} = Ideal.span {G.coeff 0, H.coeff 0} := by
  apply le_antisymm
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (resultant_mem_span_coeff_zero G H hG)
  · apply Ideal.span_le.mpr
    apply Set.pair_subset_iff.mpr
    refine ⟨Ideal.mem_span_singleton.mpr (resultant_dvd_coeff_zero_of_X_mem G H hG hX), ?_⟩
    apply Ideal.mem_span_singleton.mpr
    rw [Ideal.span_pair_comm] at hX
    apply dvd_trans _ (resultant_dvd_coeff_zero_of_X_mem H G hH hX)
    rw [resultant_comm H G]
    exact dvd_mul_left _ _

/-- The same equality stated with the three generators of the polynomial ideal. -/
theorem span_resultant_eq_of_span_eq (G H : R[X]) (hG : G.Monic) (hH : H.Monic)
    (he : Ideal.span {G, H} = Ideal.span {X, C (G.coeff 0), C (H.coeff 0)}) :
    Ideal.span {G.resultant H} = Ideal.span {G.coeff 0, H.coeff 0} := by
  apply span_resultant_eq_span_coeff_zero G H hG hH
  rw [he]
  exact Ideal.subset_span (Set.mem_insert _ _)

/-- Lift the equality from a quotient by any ideal, including the unit ideal. -/
theorem sup_span_resultant_eq_sup_span_coeff_zero (I : Ideal R) (G H : R[X])
    (hG : G.Monic) (hH : H.Monic)
    (hX : X ∈ Ideal.span {G.map (Ideal.Quotient.mk I), H.map (Ideal.Quotient.mk I)}) :
    I ⊔ Ideal.span {G.resultant H} = I ⊔ Ideal.span {G.coeff 0, H.coeff 0} := by
  let π := Ideal.Quotient.mk I
  have hm : Ideal.map π (Ideal.span {G.resultant H}) =
      Ideal.map π (Ideal.span {G.coeff 0, H.coeff 0}) := by
    rcases subsingleton_or_nontrivial (R ⧸ I) with hs | hn
    · ext z
      rw [Subsingleton.elim z 0]
      exact iff_of_true (Ideal.zero_mem _) (Ideal.zero_mem _)
    rw [Ideal.map_span, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      Set.image_singleton]
    have h := span_resultant_eq_span_coeff_zero (G.map π) (H.map π) (hG.map π) (hH.map π) hX
    rwa [hG.natDegree_map π, hH.natDegree_map π, resultant_map_map, coeff_map, coeff_map] at h
  have h := congrArg (Ideal.comap π) hm
  rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
    show Ideal.comap π ⊥ = I from Ideal.mk_ker] at h
  rw [sup_comm, h, sup_comm]

/-- The lifted equality for reduction modulo c. -/
theorem span_pair_resultant_eq_span_triple (c : R) (G H : R[X]) (hG : G.Monic) (hH : H.Monic)
    (hX : X ∈ Ideal.span {G.map (Ideal.Quotient.mk (Ideal.span {c})),
      H.map (Ideal.Quotient.mk (Ideal.span {c}))}) :
    Ideal.span {c, G.resultant H} = Ideal.span {c, G.coeff 0, H.coeff 0} := by
  rw [Ideal.span_insert, Ideal.span_insert c {G.coeff 0, H.coeff 0}]
  exact sup_span_resultant_eq_sup_span_coeff_zero _ G H hG hH hX

/-- For translated factors, the original resultant gives the same generator. -/
theorem span_pair_resultant_eq_span_triple_translate (c r : R) (g h : R[X])
    (hg : g.Monic) (hh : h.Monic) :
    let G := g.comp (X + C r)
    let H := h.comp (X + C r)
    let π := Ideal.Quotient.mk (Ideal.span {c})
    X ∈ Ideal.span {G.map π, H.map π} →
      Ideal.span {c, g.resultant h} = Ideal.span {c, G.coeff 0, H.coeff 0} := by
  intro G H π hX
  have he : G.resultant H = g.resultant h := by
    simpa only [G, H, taylor_apply] using resultant_taylor g h r
  rw [← he]
  exact span_pair_resultant_eq_span_triple c G H (hg.comp_X_add_C r) (hh.comp_X_add_C r) hX

end RSFBase

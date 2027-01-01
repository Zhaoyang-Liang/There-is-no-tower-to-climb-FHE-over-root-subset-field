import Artifact.Article.Certificates.RowAnalytic
import Artifact.Article.Certificates.RowAssembly

/-! # Exhaustion of all triples using the pair and exceptional checks -/

namespace RSF.RowCheck
variable {m i j k : ℕ} {z : Nodes}

theorem all_triples
    (hp : ∀ i < m, diagonalOK (herm z i i) ∧ ∀ j < m, pairOK m z i j)
    (he : checkSpecial m z (List.range (m / 2)) = true)
    (hij : i < j) (hjk : j < k) (hk : k < m) : tripleOK z i j k := by
  have special (a b t : ℕ) (hab : a < b) (hs : a + b + 1 = m) (ht : t < m) :
      checkThird z a b t = true := by
    have hs' := List.all_eq_true.mp he a (List.mem_range.mpr (by omega))
    rw [show m - 1 - a = b by omega] at hs'
    exact List.all_eq_true.mp hs' t (List.mem_range.mpr ht)
  by_cases h₁ : i + j + 1 = m
  · simpa [checkThird, show ¬ k < i by omega, hjk] using special i j k hij h₁ hk
  by_cases h₂ : j + k + 1 = m
  · simpa [checkThird, hij] using special j k i hjk h₂ (by omega)
  by_cases h₃ : i + k + 1 = m
  · simpa [checkThird, hij, hjk, hij.not_gt, hjk.not_gt] using
      special i k j (by omega) h₃ (by omega)
  let u : Fin 3 → ℕ := ![i, j, k]
  have hu (a) : u a < m := by
    fin_cases a <;> simp [u] <;> omega
  have hi : Function.Injective u := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [u] <;> omega
  have hu' (a b) : u a = u b ∨ u a + u b + 1 ≠ m := by
    fin_cases a <;> fin_cases b <;> simp [u] <;> omega
  exact ordinary_det (symm z) (herm z) u (fun a => (hp _ (hu a)).1)
    (fun a b h => ((hp _ (hu a)).2 _ (hu b)).2.2.1 (hi.ne h))
    (fun a b => ((hp _ (hu a)).2 _ (hu b)).2.2.2 (hu' a b))

theorem checked_schur_rows (hm : 3 ≤ m) (hM : m ≤ 74)
    (hn : checkRoots m z = true) (hp : checkPairs m z (List.range m) = true)
    (he : checkSpecial m z (List.range (m / 2)) = true)
    {v : Fin m → ℂ} (hv : Function.Injective v) (hr : ∀ i, v i ^ m - v i + 2 = 0)
    (T : Set.powersetCard (Fin m) 3) :
    let s := schurMatrix hm v T
    ‖RSFBase.realRowOperator s‖ < 102 / 125 * Real.sqrt (∑ U, ‖s U‖ ^ 2) := by
  simp only [checkRoots, checkPairs, List.all_eq_true, Bool.and_eq_true, List.mem_range,
    decide_eq_true_eq] at hn hp
  exact schur_real_certificate hm hM z (fun i hi => (hn i hi).1)
    (fun i j hij hj => (hn j hj).2 i hij)
    (fun i hi j hj => ⟨((hp i hi).2 j hj).1, ((hp i hi).2 j hj).2.1⟩)
    (fun _ _ _ => all_triples hp he) hv hr T

end RSF.RowCheck

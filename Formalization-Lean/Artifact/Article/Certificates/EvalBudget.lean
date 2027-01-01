import Artifact.Support.Analysis.EvalApprox
import Artifact.Article.Certificates.EvalReferences
import Artifact.Article.Certificates.LaurentDeviation
import Artifact.Article.Certificates.EvalScaleCertificates

/-! # Integer checks for the four pre-squaring error budgets -/

namespace RSF.EvalData
open RSFBase.EvalScale RSFBase.LaurentVector

/-- All numerical checks on the evaluation, apart from the frequency and
coefficient certificates shared with other proofs. -/
def Budget (a : Approx) (c : List ℤ) (N D : ℕ) : Prop :=
  a.ok = true ∧ a.lo ≤ 180 ∧ a.coeff.length ≤ a.lo + 513 ∧ 0 < D ∧
    deviation a c * (10 ^ 18 * D) + 2 * D * (520000 * 2 ^ 256) ≤
      N * (520000 * 2 ^ 256 * 10 ^ 18)

theorem Budget.sound {a : Input} {c : List ℤ} {N D J : ℕ}
    (hb : Budget a.enclosure c N D)
    (ha : ∀ i, |a.effective i - (a.approx i : ℝ) / 2 ^ 256| ≤ 1 / 2 ^ 256)
    (hr : Reference J c) (hJ : J = 800 ∨ J = 850) {t : ℂ} {ε : ℝ}
    (hre : |t.re| ≤ ((J : ℝ) + 1 / 8) / ((J : ℝ) + 2) + 1 / 2 ^ 24)
    (him : |t.im| ≤ 1 / 2 ^ 24) (hε : ε = 1 ∨ ε = -1) :
    let y := (ε : ℂ) * Complex.I * t
    ‖a.value y - Complex.exp ((taylorOmega J Real.pi : ℂ) * y)‖ ≤ (N : ℝ) / D := by
  obtain ⟨hok, hlo, hlen, hD, hdev⟩ := hb
  obtain ⟨hc, hmass, hinit⟩ := hr
  obtain ⟨w, hw, hr, hi, he, happrox⟩ := exists_eval_annulus_approx (d := 180)
    hJ (by decide) (by rw [hc]; decide) hmass hinit hre him hε
  exact eval_error_of_deviation hlo hlen (by rw [hc]; decide) hw hr hi
    (a.enclosure_sound ha hw hr hi he) hok happrox hdev hD

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem rs64_budget : Budget rs64.enclosure reference800 373014327 (10 ^ 20) := by
  unfold Budget
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem rs74_budget : Budget rs74.enclosure reference800 3552 (10 ^ 15) := by
  unfold Budget
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem j850_budget : Budget j850.enclosure reference850 7952 (10 ^ 14) := by
  unfold Budget
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem rs10_budget : Budget rs10.enclosure reference800 3552 (10 ^ 15) := by
  unfold Budget
  decide +kernel

end RSF.EvalData

import QCertBench.MEANSUBG.Statement
import QCertBench.KODIST.Sanity

/-!
# MEANSUBG: sanity checks (not part of the proof)

With item KODIST's one-outcome code (`P = 1` on no qubits, the value oracle `Y = X` writing the
code `1`, and the constant decoding `decConst t`, so `y ≡ t`):
* `variance_const`: a constant variable has variance `0`; `variance_two_point`: the definition
  gives `σ² = 1/4` for the fair `{0, 1}` variable on one outcome bit.
* `problem2_hyp_near`, `problem2_hyp_far`: the hypotheses of each case of Problem 2 hold together.
* `problem3_hyp`, `problem6_hyp`: the hypotheses of Problems 3 and 6 (and of `MedianBoost`) hold
  together, the latter for every `σ_bound ≥ 0` and every positive `n`.
* `affineDec_value`: `affineDec` decodes `(y − t)/r`.
* `farVote_iff`: the vote is "far" exactly when more than half of the results exceed `1/2`.
-/

namespace QCertBench.MEANSUBG.Sanity

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS QCertBench.KODIST
  QCertBench.KODIST.Sanity QCertBench.MEANSUBG

noncomputable section

lemma variance_const (t : ℝ) :
    variance (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst t) fun _ => fun _ => 1) = 0 := by
  simp [variance, mean, value, decConst]

/-- The fair `{0, 1}` variable on one outcome bit has variance `1/4`. -/
lemma variance_two_point :
    variance (fun _ : Qubits 1 => (1 / 2 : ℝ)) (fun ℓ => ((ℓ 0 : ℕ) : ℝ)) = 1 / 4 := by
  have e : ∀ f : Qubits 1 → ℝ, ∑ ℓ, f ℓ = f (fun _ => 0) + f (fun _ => 1) := by
    intro f
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    simp [Fin.sum_univ_two, Equiv.funUnique]
    rfl
  simp only [variance, mean, e]
  norm_num

lemma affineDec_value {b : ℕ} (dec : Qubits b → ℝ) (t r : ℝ) (v : Qubits b) :
    affineDec dec t r v = (dec v - t) / r :=
  rfl

lemma farVote_iff {t : ℕ} (xs : Fin t → ℝ) :
    farVote xs ↔ t < 2 * (Finset.univ.filter fun i => 1 / 2 < xs i).card :=
  Iff.rfl

/-- Problem 2, case (i): `y ≡ 0`, `μ̂ = 0`, `ε = 1`. -/
theorem problem2_hyp_near :
    IsSynthesizer 0 0 (1 : Op (0 + 0)) (fun _ => 1) ∧
      IsValueOracle 0 1 0 (Gate.X.mat : Op (0 + (1 + 0))) (fun _ => fun _ => 1) ∧
      secondMoment (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst 0) fun _ => fun _ => 1) ≤ 1 ∧
      |mean (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst 0) fun _ => fun _ => 1) - 0| ≤
        (1 : ℝ) / 2 := by
  refine ⟨⟨_, trivial_synth⟩, x_valueOracle, ?_, ?_⟩
  · rw [secondMoment_const]
    norm_num
  · rw [mean_const]
    norm_num

/-- Problem 2, case (ii): `y ≡ 1`, `μ̂ = 0`, `ε = 1/2`, so `ε ≤ |μ − μ̂| ≤ 2ε` and `s² = 1`. -/
theorem problem2_hyp_far :
    secondMoment (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst 1) fun _ => fun _ => 1) ≤ 1 ∧
      (1 / 2 : ℝ) ≤
        |mean (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst 1) fun _ => fun _ => 1) - 0| ∧
      |mean (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst 1) fun _ => fun _ => 1) - 0| ≤
        2 * (1 / 2 : ℝ) := by
  rw [secondMoment_const, mean_const]
  norm_num

/-- Problem 3: `y ≡ t` with `|t| ≤ 1` has `s ≤ 1`. -/
theorem problem3_hyp (t : ℝ) (ht : |t| ≤ 1) :
    secondMoment (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst t) fun _ => fun _ => 1) ≤ 1 := by
  rw [secondMoment_const, ← sq_abs]
  nlinarith [abs_nonneg t]

/-- Problem 6 and `MedianBoost`: `y ≡ t` has `σ = 0 ≤ σ_bound` for every `σ_bound ≥ 0`. -/
theorem problem6_hyp (t σb : ℝ) (n : ℕ) (hn : 0 < n) (hσ : 0 ≤ σb) :
    0 < n ∧ 0 ≤ σb ∧
      variance (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst t) fun _ => fun _ => 1) ≤
        σb ^ 2 := by
  refine ⟨hn, hσ, ?_⟩
  rw [variance_const]
  positivity

end

end QCertBench.MEANSUBG.Sanity

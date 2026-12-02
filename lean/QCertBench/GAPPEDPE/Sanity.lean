import QCertBench.GAPPEDPE.Statement
import QCertBench.CIRCUIT.Main

/-!
# GAPPEDPE: sanity checks

Not part of the proof. They show that the hypotheses of `Lemma22` can hold together, in both of its cases:

* **Every phase occurs** (`hyps_hold`): for every `q`, `θ` and unit `ψ`, the unitary `U = e^{iθ} I` has `ψ` as an
  eigenvector with phase `θ`.
* **Both cases are non-empty** (`cases_nonempty`): for every `φ ∈ (0, 1/4]`, `θ = 0` has `|θ| ≤ φ` and `θ = 1` has
  `2φ ≤ |θ| ≤ 1`.
* **The parameters** (`reps_pos`, `two_le_estBits`): at least one run, and at least two estimate qubits.
-/

namespace QCertBench.GAPPEDPE.Sanity

open QCertBench.CIRCUIT QCertBench.GAPPEDPE Matrix

noncomputable section

/-- **The hypotheses hold**: `U = e^{iθ} I` is unitary and every vector is its eigenvector with phase `θ`. -/
theorem hyps_hold (q : ℕ) (θ : ℝ) (ψ : State q) :
    ((Complex.exp ((θ : ℂ) * Complex.I)) • (1 : Op q)) ∈ unitaryGroup (Qubits q) ℂ ∧
      act ((Complex.exp ((θ : ℂ) * Complex.I)) • (1 : Op q)) ψ =
        Complex.exp ((θ : ℂ) * Complex.I) • ψ := by
  refine ⟨?_, ?_⟩
  · have hs : star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      show (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = _
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one, hs,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  · rw [act_smul, _root_.smul_apply, act_one, one_apply_eq_self]

/-- **Both cases of Lemma 22 occur** for every `φ ∈ (0, 1/4]`. -/
theorem cases_nonempty {φ : ℝ} (hφ : 0 < φ) (hφ4 : φ ≤ 1 / 4) :
    (|(0 : ℝ)| ≤ φ ∧ -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1) ∧ (2 * φ ≤ |(1 : ℝ)| ∧ -1 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1) := by
  refine ⟨⟨by simp [hφ.le], by norm_num, by norm_num⟩, ⟨?_, by norm_num, le_rfl⟩⟩
  rw [abs_one]
  linarith

/-- At least one run. -/
theorem reps_pos (ε : ℝ) : 1 ≤ reps ε :=
  Nat.le_add_left 1 _

/-- At least two estimate qubits (the second term of `estBits` is `⌈log₂ (5/2)⌉ = 2`). -/
theorem two_le_estBits (φ : ℝ) : 2 ≤ estBits φ := by
  have h : ⌈Real.logb 2 (1 / (2 * (1 / 4 : ℝ)) + 1 / 2)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor
    · rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      norm_num
    · rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
  unfold estBits
  rw [h]
  omega

end

end QCertBench.GAPPEDPE.Sanity
